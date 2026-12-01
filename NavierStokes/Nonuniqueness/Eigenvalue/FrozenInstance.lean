/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.FrozenResidual
public import NavierStokes.Nonuniqueness.Eigenvalue.FrozenAmplification
public import NavierStokes.Nonuniqueness.Eigenvalue.Certificates
public import NavierStokes.Nonuniqueness.Profile.FluidCompensation
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Gram

/-!
# The eigenvalue certificates of the frozen odd fields

`frozenEigenvalueCertificates_of_ball`: the instance `EigenvalueCertificates frozenOddFields
oddDualWeight` from the remaining inputs: a split of the exact correction, the node values of
the ball energies of the compensated dual fields less the frozen tables with their weighted sum
(`frozen_residual_field_of_rule`), and the enclosures of the ball cross integrals with a passing
determinant check and its fit (`frozen_det_neg_of_ball`). The odd capture certificate (the
instance of `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Gram`), the fluid compensation
(`frozen_fluid_compensation`), the scale of the fields and the amplification
(`frozen_amplification`) are proved.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar CAS.Numerics NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Ball Real Finset

set_option maxRecDepth 2000 in
/-- **The eigenvalue certificates of the frozen odd fields** from the split of the exact
correction and the ball enclosures. -/
theorem frozenEigenvalueCertificates_of_ball (hsplit : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂)
    {y e : Fin 25 → ℕ → Fin 32 → ℝ}
    (hy : ∀ a, ∀ p < 40, ∀ i, |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
      ‖Determinant.compensatedOddEigenfunction publishedCompensation a
          (PDE.CoordinateSystems.Spherical.point (radialRule.panelNode 0 32 40 p i) θ 0) -
        oddFrozenTable a
          (PDE.CoordinateSystems.Spherical.point (radialRule.panelNode 0 32 40 p i) θ 0)‖ ^ 2 *
          sin θ) - y a p i| ≤ e a p i)
    (hsum : ∑ a, (ampKHi a a : ℝ) * ballRuleBound (y a) (e a) ≤ 39 / 10 ^ 7)
    {X₀ Lf U Pf : Fin 25 → Fin 25 → ℤ} {a b c' : ℕ} {f p ε : ℚ}
    (hcheck : detSignCheck X₀ Lf U Pf a b c' f p ε = true)
    {Lc : Fin 25 → Fin 25 → ℝ} {εL : ℝ}
    (hL : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation i x,
          (frozenOddFields j).cartesianVelocity x⟫) - Lc i j| ≤ εL)
    (hfit : ∀ i j, max |((ampKLo i j : ℚ) : ℝ) * Lc i j - ((X₀ i j : ℝ) / 2 ^ a -
        (if i = j then 1 else 0))| |((ampKHi i j : ℚ) : ℝ) * Lc i j - ((X₀ i j : ℝ) / 2 ^ a -
          (if i = j then 1 else 0))| + ((ampKHi i j : ℚ) : ℝ) * εL ≤ (ε : ℝ)) :
    EigenvalueCertificates frozenOddFields oddDualWeight where
  odd_capture := inferInstance
  fluid_compensation := frozen_fluid_compensation
  exact_split := hsplit
  scale_eq := frozenOddFields_scale_eq
  amplification := frozen_amplification
  residual := frozen_residual_field_of_rule hy hsum
  det_neg := not_le.mpr (frozen_det_neg_of_ball hcheck hL hfit)

end NavierStokes.Nonuniqueness.Eigenvalue
