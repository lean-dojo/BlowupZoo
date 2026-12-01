/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallBlockNode
public import NavierStokes.Nonuniqueness.Exact.Forcing.SectorQRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberFieldRows
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.InnerCombination

/-!
# The pairing of a field with a field `q_j` of the odd sector is an integral over the ball

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 39 and 43) is bounded through 25 numbers `⟨T⁰, q_j⟩`: the pairings over `ℝ³` of the part
`T⁰` of the residual that is known through tables with the fields `q_j = (λ̄_j)⁻¹ Q ψ̄_j` of the
odd sector (the pairings in the sum of the hypothesis `hP` of
`integral_norm_sq_auxiliaryResidual_sub_smul_le`). A rule on the ball of radius `32` can
enclose such a number only if it is the integral over that ball of a function that is defined
at every point. Which integral is it?

## The idea

`Q` vanishes outside `Ω = B(0, 32)`, so `⟨g, q_j⟩` vanishes there for every field `g`. The
retained eigenfunction `ψ̄_j` is a representative of an `L²` class; on `Ω` it agrees almost
everywhere with its smooth function `oddPsiFun j`, a combination of Bessel fields. So

`∫ ⟨g, q_j⟩ = (λ̄_j)⁻¹ ∫_Ω ⟨Q (oddPsiFun j), g⟩`.

Nothing is asked of `g`: the two integrands agree almost everywhere on `ℝ³` after the second is
set to zero outside `Ω`, so the identity holds whether they are integrable or not.

## Main results

* `integral_inner_smul_Q_psiOdd_eq_setIntegral` (scope: all real `c`, all `j < 25`, all fields
  `g`): `∫ ⟨c Q ψ̄_j, g⟩ = c ∫_Ω ⟨Q (oddPsiFun j), g⟩`.
* `integral_inner_qOdd_eq_setIntegral` (all `j < 25`, all fields `g`):
  `∫ ⟨g, q_j⟩ = (λ̄_j)⁻¹ ∫_Ω ⟨Q (oddPsiFun j), g⟩`.
* An `example`: `integral_inner_Q_psiOdd_eq` (`Exact/OddFields/BallBlockNode.lean`), the
  statement for a stored odd field and a scale `2^σ`, is the case `c = 1` of the first.

## Relations

Uses `PDE.Analysis.integral_inner_smul_apply_left_eq_setIntegral`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/InnerCombination.lean`, staged),
`Q_apply_eq_zero_of_notMem_ball` (`Exact/Forcing/SectorQRule.lean`), `psiOdd_ae` and
`oddPsiFun` (`Exact/Forcing/NovemberFieldRows.lean`) and `qOdd`
(`Exact/Candidates/FiniteRank.lean`). The left side of
`integral_inner_qOdd_eq_setIntegral` is `coordOdd g j` of `FiniteRank.lean`, by definition.
`integral_inner_qOdd_eq` (`Exact/Forcing/OddQRule.lean`) is the twin for two fields `q_a`, `q_b`,
with both modes replaced. `crossQPhiRawOdd_eq` (`Exact/OddFields/BallCrossNode.lean`) is the
identity for `g` an odd inverse field, written with the integrand `oddCrossFun`; its proof calls
the staged lemma, and no `example` links it here.
`integral_norm_sq_auxiliaryResidual_sub_smul_le` (`Exact/AuxSolve/Reduction.lean`) has the left
side of `integral_inner_qOdd_eq_setIntegral` at `g = T⁰ = auxiliaryTablePart η` in the sum of its
hypothesis `hP`, and `AuxSolve.abs_integral_inner_qOdd_sub_le`
(`ExactCert/AuxSolve/BallPairingRule.lean`) is the user of the identity.

## What stays open

No integral over the ball is evaluated here. The enclosure of the right side for `g = T⁰` needs
a node family on the ball and a radial rule: the invariance of the integrand under the
rotations about the axis, its integrability on the ball, its radial function with bounds of
the derivatives, and the angular integrals at the nodes. None of these is in this module.
-/

@[expose] public noncomputable section

open MeasureTheory Metric
open NavierStokes.Nonuniqueness.Exact.Forcing
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-- **The pairing of a multiple of `Q ψ̄_j` with any field is an integral over the ball.** For
every real `c`, every `j < 25` and every field `g` on `ℝ³`,

`∫ ⟨c Q ψ̄_j, g⟩ = c ∫_Ω ⟨Q (oddPsiFun j), g⟩`, `Ω = B(0, 32)`,

with the retained odd eigenfunction `ψ̄_j = psiOdd j` on the left and its smooth function
`oddPsiFun j` on the right. `Q` vanishes outside `Ω`, and on `Ω` the two functions agree almost
everywhere. Nothing is asked of `g`. It is
`PDE.Analysis.integral_inner_smul_apply_left_eq_setIntegral` for the November `Q`. -/
theorem integral_inner_smul_Q_psiOdd_eq_setIntegral (c : ℝ) (j : Fin 25) (g : ℝ^3 → ℝ^3) :
    ∫ y, ⟪c • Q y (psiOdd j y), g y⟫ =
      c * ∫ y in ball (0 : ℝ^3) 32, ⟪Q y (oddPsiFun j y), g y⟫ :=
  PDE.Analysis.integral_inner_smul_apply_left_eq_setIntegral (μ := volume)
    (A := fun x ↦ ⇑(Q x)) Q_apply_eq_zero_of_notMem_ball c (psiOdd_ae j)
    (Filter.EventuallyEq.refl _ g)

/-- **The pairing of any field with `q_j` is an integral over the ball.** For every `j < 25`
and every field `g` on `ℝ³`,

`∫ ⟨g, q_j⟩ = (λ̄_j)⁻¹ ∫_Ω ⟨Q (oddPsiFun j), g⟩`, `Ω = B(0, 32)`,

with `q_j = qOdd j = (λ̄_j)⁻¹ Q ψ̄_j` and the smooth function `oddPsiFun j` of `ψ̄_j`. The left
side is the number `coordOdd g j`. The integrand on the right is defined at every point, so
its values on a meridian and its angular integrals make sense. Nothing is asked of `g`. It is
`integral_inner_smul_Q_psiOdd_eq_setIntegral` at `c = (λ̄_j)⁻¹`, after the two factors of the
inner product on the left are exchanged. -/
theorem integral_inner_qOdd_eq_setIntegral (j : Fin 25) (g : ℝ^3 → ℝ^3) :
    ∫ y, ⟪g y, qOdd j y⟫ =
      (oddEigenTable.eigenvalue j)⁻¹ *
        ∫ y in ball (0 : ℝ^3) 32, ⟪Q y (oddPsiFun j y), g y⟫ := by
  have h := integral_inner_smul_Q_psiOdd_eq_setIntegral (oddEigenTable.eigenvalue j)⁻¹ j g
  have hc : ∀ y : ℝ^3, ⟪g y, qOdd j y⟫ =
      ⟪(oddEigenTable.eigenvalue j)⁻¹ • Q y (psiOdd j y), g y⟫ := fun y ↦ real_inner_comm _ _
  simp only [hc]
  exact h

/-- `integral_inner_Q_psiOdd_eq` (`Exact/OddFields/BallBlockNode.lean`), the pairing of
`Q ψ̄_a` with a stored odd field as `2^σ` times the integral over the ball of the integrand
`crossFun`, is the case `c = 1`, `g` the stored field, of
`integral_inner_smul_Q_psiOdd_eq_setIntegral`: the integrand `crossFun` is the pairing over
`2^σ`. -/
example : type_of% @integral_inner_Q_psiOdd_eq := by
  intro M' L' a B σ
  have h := integral_inner_smul_Q_psiOdd_eq_setIntegral 1 a B.cartesianVelocity
  simp only [one_smul, one_mul] at h
  have h2 : (2 : ℝ) ^ σ ≠ 0 := by positivity
  have hpt : ∀ x : ℝ^3, crossFun compensation 32 (oddPsiFun a) B σ x =
      ⟪Q x (oddPsiFun a x), B.cartesianVelocity x⟫ / 2 ^ σ := fun _ ↦ rfl
  have hI : (2 : ℝ) ^ σ * ∫ x in ball (0 : ℝ^3) 32,
        crossFun compensation 32 (oddPsiFun a) B σ x =
      ∫ x in ball (0 : ℝ^3) 32, ⟪Q x (oddPsiFun a x), B.cartesianVelocity x⟫ := by
    simp only [hpt]
    rw [integral_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h2]
  rw [hI]
  exact h

end NavierStokes.Nonuniqueness.Exact.November
