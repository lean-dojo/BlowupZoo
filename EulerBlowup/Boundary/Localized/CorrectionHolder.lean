/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.Correction
public import PDE.Fluid.Incompressible.HalfPlane.DecayingHessian
import PDE.Fluid.Incompressible.HalfPlane.DecayingVorticity
import PDE.Spaces.Sobolev.Boundary.Geometry.HalfSpace

/-!
# Two inputs of Proposition 6.9 with a Hölder hypothesis on the source (Part I, (6.35)-(6.36))

## Motivation

Proposition 6.9 measures the source `Ω†` partly by the Hessian of its Green potential, and
(6.36) replaces this Hessian by a Hölder norm of `Ω†`. Two facts are needed for that: which
potential is the Green potential of `Ω†`, and how does `Ω†` decay? (step 2 of the Euler outline,
the elliptic estimates; question `bb-euler`)

## The idea

Part I, Proposition 6.9, measures the source `Ω† = ω r^{3/2}` by
`M = ‖Ω† (|x|⁻¹ + |x|^β)‖_∞ + ‖χ₃ ∇²(-Δ)⁻¹Ω†‖_∞` ((6.35)), and (6.36) bounds the Hessian part by
`‖Ω† (|x|⁻¹ + |x|^β)‖_∞ + ‖⟨x⟩^{-p} Ω†‖_{C^α}`. The Hessian bound comes from the embedding
(6.60) for decaying sources, which is a statement about the grouped quadrant potential of a
source with a decay bound.

The weighted sup bound gives the decay `|Ω†(y)| ≤ 2M (1 + |y|)^{-1/16}`, first on the open upper
half-plane and then, by continuity, on the closed one. Since `Ω†` vanishes on the closed upper
half-plane outside the disc of radius `S`, the Green potential `G[Ω†]` of Section 6.2 is the
grouped quadrant potential of `Ω†`
(`halfSpaceGreenPotential_weightedVorticity_eq_quadrantPotential`), the potential to which the
embedding applies.

## Main results

The scope is **all** scales, vorticities and streams with `IsSupportedRescaledStream c S ω φ`.

* `halfSpaceGreenPotential_weightedVorticity_eq_quadrantPotential`:
  `G[Ω†] = quadrantPotential Ω†` on the whole plane.
* `abs_weightedVorticity_le_of_weighted`: if `|Ω†(y)| (|y|⁻¹ + |y|^{1/16}) ≤ M` on the open
  upper half-plane, then `|Ω†(y)| ≤ 2M (1 + |y|)^{-1/16}` on the closed upper half-plane.

## Relations

The source `weightedVorticity` and the class `IsSupportedRescaledStream` are in
`Localized/Setting.lean`. The identity of the two potentials for a continuous, compactly
supported source odd in `x` (`IncompressibleFlow.halfSpaceGreenPotential_eq_quadrantPotential`)
and the embedding (`IncompressibleFlow.exists_abs_hessian_le_of_weighted`) are in PDEAtlas.

`Velocity/MainTermsNorm.lean` uses the two lemmas in `exists_correctedSource_le_of_weighted`:
Proposition 6.9 with the Hessian hypothesis of `exists_correctedSource_le`
(`Localized/Correction.lean`) replaced by the weighted Hölder form (6.36).

## What stays open

Nothing in this module. Proposition 6.9 with the Hölder hypothesis is not proved here but in
`Velocity/MainTermsNorm.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Proposition 6.9, (6.35)-(6.36),
  (6.60).
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace Boussinesq.BoundaryBlowup
open scoped Topology
open PDE.Analysis (evenReflection evenReflection_of_nonneg continuous_evenReflection
  hasCompactSupport_evenReflection_of_eq_zero)

open SobolevSpace.HalfSpace (closure_upper_two)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {c S : ℝ} {ω φ : ℝ^2 → ℝ}

/-- **The Green potential of `Ω†` is its grouped quadrant potential.** Under the hypotheses of
Section 6.2, `G[Ω†] = quadrantPotential Ω†` on the whole plane. -/
theorem halfSpaceGreenPotential_weightedVorticity_eq_quadrantPotential
    (hS : IsSupportedRescaledStream c S ω φ) :
    halfSpaceGreenPotential (weightedVorticity c ω) =
      quadrantPotential (weightedVorticity c ω) := by
  set F := evenReflection (weightedVorticity c ω)
  have hFcont : Continuous F :=
    continuous_evenReflection (continuous_weightedVorticity hS.continuous).continuousOn
  have hFc : HasCompactSupport F := by
    refine hasCompactSupport_evenReflection_of_eq_zero (R := S) fun y hy hyS ↦ ?_
    simp [weightedVorticity, hS.support y hy hyS.le]
  have hFeq : ∀ y, 0 ≤ y 1 → F y = weightedVorticity c ω y := fun y hy ↦
    evenReflection_of_nonneg (g := weightedVorticity c ω) hy
  have hFodd : ∀ y, 0 ≤ y 1 → F (PDE.Common.coordinateReflection 0 y) = -F y := by
    intro y hy
    have hy' : 0 ≤ (PDE.Common.coordinateReflection 0 y) 1 := by
      rwa [PDE.Common.coordinateReflection_apply_of_ne 0 1 (by decide)]
    rw [hFeq _ hy', hFeq y hy, weightedVorticity_coordinateReflection hS.odd hy]
  have h1 : halfSpaceGreenPotential (weightedVorticity c ω) = halfSpaceGreenPotential F :=
    halfSpaceGreenPotential_congr fun y hy ↦ (hFeq y (le_of_lt hy)).symm
  have h2 : quadrantPotential (weightedVorticity c ω) = quadrantPotential F :=
    GreenFunction.quadrantPotential_congr fun y hy ↦ (hFeq y (le_of_lt hy.2)).symm
  rw [h1, h2]
  funext x
  exact IncompressibleFlow.halfSpaceGreenPotential_eq_quadrantPotential hFcont hFc hFodd x

/-- `1 ≤ 2 (1 + t)^{-1/16} (t⁻¹ + t^{1/16})` for `t > 0`. -/
private theorem one_le_two_mul_rpow {t : ℝ} (ht : 0 < t) :
    1 ≤ 2 * (1 + t) ^ (-(1 / 16) : ℝ) * (t ^ (-1 : ℝ) + t ^ (1 / 16 : ℝ)) := by
  have hpos : 0 < (1 + t) ^ (1 / 16 : ℝ) := by positivity
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hpos]
  rcases le_total t 1 with h1 | h1
  · have hle : (1 + t) ^ (1 / 16 : ℝ) ≤ 2 := by
      calc (1 + t) ^ (1 / 16 : ℝ) ≤ (1 + t) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ 2 := by rw [Real.rpow_one]; linarith
    have hinv : 1 ≤ t ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; exact one_le_inv₀ ht |>.mpr h1
    have h0 : 0 ≤ t ^ (1 / 16 : ℝ) := by positivity
    nlinarith
  · have hle : (1 + t) ^ (1 / 16 : ℝ) ≤ 2 * t ^ (1 / 16 : ℝ) := by
      calc (1 + t) ^ (1 / 16 : ℝ) ≤ (2 * t) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 2 ^ (1 / 16 : ℝ) * t ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) ht.le
        _ ≤ 2 * t ^ (1 / 16 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have h0 : 0 ≤ t ^ (-1 : ℝ) := by positivity
    nlinarith

/-- The weighted sup bound of Proposition 6.9 gives the decay `|Ω†(y)| ≤ 2M (1 + |y|)^{-1/16}` on
the closed upper half-plane. -/
theorem abs_weightedVorticity_le_of_weighted (hS : IsSupportedRescaledStream c S ω φ) {M : ℝ}
    (hM : ∀ y : ℝ^2, 0 < y 1 →
      |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ M) :
    ∀ y : ℝ^2, 0 ≤ y 1 → |weightedVorticity c ω y| ≤ 2 * M * (1 + ‖y‖) ^ (-(1 / 16) : ℝ) := by
  have hopen : ∀ y ∈ HalfSpace.upper 2,
      |weightedVorticity c ω y| ≤ 2 * M * (1 + ‖y‖) ^ (-(1 / 16) : ℝ) := by
    intro y hy
    have hy1 : 0 < y 1 := hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hy1
    have hw := one_le_two_mul_rpow hy0
    have hM' := hM y hy1
    calc |weightedVorticity c ω y|
        ≤ |weightedVorticity c ω y| *
            (2 * (1 + ‖y‖) ^ (-(1 / 16) : ℝ) * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ))) :=
          le_mul_of_one_le_right (abs_nonneg _) hw
      _ = 2 * (1 + ‖y‖) ^ (-(1 / 16) : ℝ) *
            (|weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ))) := by ring
      _ ≤ 2 * (1 + ‖y‖) ^ (-(1 / 16) : ℝ) * M := by gcongr
      _ = 2 * M * (1 + ‖y‖) ^ (-(1 / 16) : ℝ) := by ring
  intro y hy
  have hcl : y ∈ closure (HalfSpace.upper 2) := by rw [closure_upper_two]; exact hy
  refine le_on_closure hopen
    ((continuous_weightedVorticity hS.continuous).abs.continuousOn) ?_ hcl
  refine (continuous_const.mul ?_).continuousOn
  exact (continuous_const.add continuous_norm).rpow_const fun z ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖).ne'

end Euler.BoundaryBlowup
