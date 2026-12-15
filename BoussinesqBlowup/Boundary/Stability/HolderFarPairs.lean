/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance

/-!
# The two-point stability condition on far pairs

## Motivation

Why does the two-point stability condition (D.16) hold on the pairs of points that both lie
outside the inner box `[0, Y₂]²`, without a check at every pair? This module derives it from
finitely many far-field numbers (step 4 of the outline, the bootstrap; question `bb-steps`).

## The idea

Chen and Hou, Supplementary material I, Section 8.7 (case (b) of Section 8). The condition (D.16)
of Part I, Appendix D.1 at a pair `(x, z)` is `λ E_* ≤ -d_{x,z} E_* - L - NF`: the two-point
damping `d_{x,z}` must leave the margin `λ E_*` after the linear coefficient `L` and the nonlinear
table `NF`. The two-point damping is the damping `d^num_{j,L}(ψⱼ)` of the Hölder weight at a base
point, plus the rate of change of the gap weight `gⱼ(x - z)` along the numerical transport
`b^N = c̄_l x + ū^N`. For pairs with both points outside the box `[0, Y₂]²` it is close to its
limit `d_{j,M} - c̄_l/2`:

* the damping `d^num_{j,L}(ψⱼ)` at the base point is at most `FarPairBudget.damping`, the limit
  `d_{j,M} = c̄_l dⱼ + cⱼ c̄_ω^N` (`d = (-1/6, 1/6, 1/6)`, `c = (1, 2, 2)`) plus the far-field
  velocity bounds (`FrozenProfile.dampingCoefficient_holderWeight_le`);
* the dilation contributes exactly `-c̄_l/2`. Each coordinate leg of the exterior path costs
  its length times the corresponding velocity gradient bound. `FarPairBudget.gapDamping`
  applies the gap modulus to those two component increments on the same direction.

With one number that bounds the linear coefficient on far pairs and one number for the nonlinear
table, (D.16) follows from one comparison for each component and direction.
In the bundle `Y₂` is the edge `B.innerEdge` of the inner box.

## Main results

* `FarPairCertificates.holder_le`: (D.16) on the ordered far pairs for every base point,
  `λ E_* ≤ -d_{x,z} E_* - linearHolderBound - b.nonlinear j x z`, with the prices
  of `FarPairCertificates` (all profiles, velocity approximations, budgets and
  edges `Y₂` with the hypotheses `FarPairCertificates` and `FarPairBudget.IsVelocityBound`; all
  pairs `x₁ ≤ z₁` of distinct points outside `[0, Y₂]²`).
* `FarPairCertificates.holderDampingCoefficient_le`: the two-point damping of two distinct far
  points with a far base point is at most `b.damping P j + b.gapDamping P j (x - z)`
  (all such points, same hypotheses).
* `FarPairCertificates.dampingCoefficient_le`: `d^num_{j,L}(ψⱼ) ≤ b.damping P j` at every point
  outside the box (all far points, same hypotheses).
* `FarPairCertificates.abs_numericalVelocity_sub_le`:
  each velocity increment costs `B₁ₖ |x₁ - z₁| + B₂ₖ |x₂ - z₂|` outside the box (all far
  points, with `FarPairBudget.IsVelocityBound` alone).

## Relations

The hypothesis `FarPairCertificates` and the numbers `FarPairBudget.damping` and
`FarPairBudget.gapDamping` are defined in `Interfaces/HolderFarFieldCertificates.lean`, the linear
coefficient `FrozenProfile.linearHolderBound` in `Interfaces/HolderBounds.lean`, and the two-point
damping `FrozenProfile.holderDampingCoefficient` in `Interfaces/Certificates.lean`. The damping at
one point is bounded by `FrozenProfile.dampingCoefficient_holderWeight_le`
(`Stability/FarFieldWeights.lean`). The gap rate is bounded by
`FrozenProfile.holderGapRate_numericalTransport_le` and `holderGapRateModulus_le_of_abs_le`,
with `PDE.Analysis.abs_sub_le_of_partialDeriv_le_offSquare` for the two coordinate legs.

`inequalityCertificates_glue` (`Stability/FarFieldGlue.lean`) uses
`FarPairCertificates.holder_le` with the base point `x` on the pairs that are neither box pairs
nor separated pairs. With `SeparatedPairCertificates.holder`
(`Stability/HolderLargeDistance.lean`) and the inequalities on the box (`NumericalBounds.box`)
this gives (D.16) on the whole quadrant, in `Certificates.inequality`, which the bootstrap
`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` uses. The three bounds listed after
`FarPairCertificates.holder_le` are used only in this module.

## What stays open

The hypothesis `FarPairCertificates` is not proved here; in the bundle it is the field
`NumericalBounds.farPair`. It holds the bound `b.linear` of the linear coefficient on far pairs
and the inequality between the far-field numbers. None of these numbers is computed. The bounds
of the profile velocity and of its coordinate derivatives outside the box,
`FarPairBudget.IsVelocityBound`, are proved in `Stability/FarFieldGlue.lean`
(`ProfileVelocityBounds.farPair`) from the stored bounds of the numerical stream. The exterior
allocation dominates the nonlinear forcing on far pairs by construction.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Appendix D.1, (D.16), and
  Supplementary material I, Sections 8.7.3-8.7.4.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE.Analysis

set_option linter.missingDocs true

namespace FarPairCertificates

variable {P : FrozenProfile} {A : VelocityApproximation} {v : VelocityBudget A}
  {b : FarPairBudget} {rate Y₂ : ℝ}

/-- The damping at a far point is at most `b.damping P j`: outside `[0, Y₂]²`, the damping
`d^num_{j,L}(ψⱼ)` of the Hölder weight is at most its limit `d_{j,M}` plus the slope bound of the
weight times the bounds of `|ū^N₁/x₁|` and `|v̄^N|/|x|`, plus the bound of `|ū^N_x|` for the second
and third components. It is the one-point half of the two-point damping on far pairs. Proof:
`FrozenProfile.dampingCoefficient_holderWeight_le`, which holds at every point of the quadrant,
and the three velocity bounds `FarPairBudget.IsVelocityBound` of the far region. -/
theorem dampingCoefficient_le (hcl : 0 ≤ P.spatialRate)
    (hv : b.IsVelocityBound P Y₂) (j : Fin 3) {x : ℝ^2} (hx : x ∈ farRegion Y₂) :
    P.dampingCoefficient j (holderWeight j) x ≤ b.damping P j := by
  obtain ⟨h₀, h₁, h₂⟩ := hv.1 x hx
  have h := P.dampingCoefficient_holderWeight_le hcl j hx.1
  have hs : 0 ≤ holderSlope j := by fin_cases j <;> norm_num [holderSlope]
  have e₀ := mul_le_mul_of_nonneg_right h₀ hs
  have e₁ := mul_le_mul_of_nonneg_right h₁ hs
  have e₂ : (if j = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) ≤
      if j = 0 then 0 else b.velocityStrain := by
    split_ifs
    · exact le_rfl
    · exact h₂
  unfold FarPairBudget.damping
  linarith

/-- On far pairs the velocity increment of component `k` is bounded by the two coordinate
lengths times their respective gradient caps. Both legs stay outside the open square of edge
`ρ = min(max(x₁, x₂), max(z₁, z₂)) > Y₂`, the points of the quadrant outside that square are far
points, and `PDE.Analysis.abs_sub_le_of_partialDeriv_le_offSquare` applies with the bounds
`FarPairBudget.IsVelocityBound`. -/
theorem abs_numericalVelocity_sub_le (hv : b.IsVelocityBound P Y₂) (k : Fin 2)
    {x z : ℝ^2} (hx : x ∈ farRegion Y₂) (hz : z ∈ farRegion Y₂) :
    |P.numericalVelocity x k - P.numericalVelocity z k| ≤
      b.velocityGradient 0 k * |x 0 - z 0| + b.velocityGradient 1 k * |x 1 - z 1| := by
  set ρ := min (max (x 0) (x 1)) (max (z 0) (z 1))
  have hxρ : Y₂ < max (x 0) (x 1) := by
    rcases hx.2 with h | h
    · exact h.trans_le (le_max_left _ _)
    · exact h.trans_le (le_max_right _ _)
  have hzρ : Y₂ < max (z 0) (z 1) := by
    rcases hz.2 with h | h
    · exact h.trans_le (le_max_left _ _)
    · exact h.trans_le (le_max_right _ _)
  have hρ : Y₂ < ρ := lt_min hxρ hzρ
  have hfar : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (ρ ≤ y 0 ∨ ρ ≤ y 1) → y ∈ farRegion Y₂ :=
    fun y h0 h1 hy ↦ ⟨⟨h0, h1⟩, hy.imp (hρ.trans_le) (hρ.trans_le)⟩
  have hmax : ∀ y : ℝ^2, ρ ≤ max (y 0) (y 1) → ρ ≤ y 0 ∨ ρ ≤ y 1 := fun y h ↦ by
    rcases le_total (y 0) (y 1) with h' | h'
    · exact Or.inr (by rwa [max_eq_right h'] at h)
    · exact Or.inl (by rwa [max_eq_left h'] at h)
  exact abs_sub_le_of_partialDeriv_le_offSquare (f := fun y ↦ P.numericalVelocity y k)
    (fun y h0 h1 hy ↦ (hv.2 y (hfar y h0 h1 hy) k).1)
    (fun y h0 h1 hy ↦ (hv.2 y (hfar y h0 h1 hy) k).2 0)
    (fun y h0 h1 hy ↦ (hv.2 y (hfar y h0 h1 hy) k).2 1)
    hx.1.1 hx.1.2 hz.1.1 hz.1.2 (hmax x (min_le_left _ _)) (hmax z (min_le_right _ _))

/-- The two-point damping on far pairs is at most `b.damping P j + b.gapDamping P j (x - z)`: for
distinct points `x`, `z` and a base point `p`, all outside `[0, Y₂]²`, the sum
`d^num_{j,L}(ψⱼ)(p) + r(x - z, b^N(x) - b^N(z))` of the damping at `p` and of the gap rate `r` is
at most `d_{j,M} - c̄_l/2` plus the terms with the far-field velocity bounds. This is the damping
term of (D.16) on far pairs. Proof: `dampingCoefficient_le` at the base point; for the gap rate,
the dilation gives `-c̄_l/2` (`FrozenProfile.holderGapRate_numericalTransport_le`), and the
modulus is monotone in the component magnitudes of `e = ū^N(x) - ū^N(z)`. Use the coordinate
leg bounds on that same displacement `h = x - z`. -/
theorem holderDampingCoefficient_le (hcl : 0 ≤ P.spatialRate)
    (hv : b.IsVelocityBound P Y₂) (j : Fin 3) {p x z : ℝ^2} (hp : p ∈ farRegion Y₂)
    (hx : x ∈ farRegion Y₂) (hz : z ∈ farRegion Y₂) (hxz : x ≠ z) :
    P.holderDampingCoefficient j p x z ≤ b.damping P j + b.gapDamping P j (x - z) := by
  have hr := P.holderGapRate_numericalTransport_le j hxz
  have he (k : Fin 2) : |(P.numericalVelocity x - P.numericalVelocity z) k| ≤
      FarPairBudget.matrixIncrement b.velocityGradient (x - z) k :=
    abs_numericalVelocity_sub_le hv k hx hz
  have hκ := holderGapRateModulus_le_of_abs_le j (x - z) (he 0) (he 1)
  have hd := dampingCoefficient_le hcl hv j hp
  unfold FrozenProfile.holderDampingCoefficient FarPairBudget.gapDamping
  linarith

/-- **(D.16) on far pairs**, Supplement I, Section 8.7: for ordered pairs `x₁ ≤ z₁` with both
points outside `[0, Y₂]²` and every base point,
`λ E_* ≤ -d_{x,z} E_* - linearHolderBound - b.nonlinear j x z`, where `d_{x,z}` is the two-point
damping at the base point and `linearHolderBound` is taken at the level `E_*`. It gives the
two-point stability condition on the pairs that are neither box pairs nor separated pairs
(`inequalityCertificates_glue`). Proof: `holderDampingCoefficient_le` for the damping, the separate
linear cost bound, and the inequality between the far-field numbers. This gives the
optional sufficient form; the exterior certificate itself asks only the joint inequality. -/
theorem holder_le {nonlin : Fin 3 → ℝ} (linear : ∀ j, ∀ x ∈ farRegion Y₂, ∀ z ∈ farRegion Y₂,
    x 0 ≤ z 0 → x ≠ z → ∀ base,
    P.linearHolderBound A v j base x z energyThreshold ≤ b.linear j)
    (nonlinear : ∀ j, ∀ x ∈ farRegion Y₂, ∀ z ∈ farRegion Y₂,
      x 0 ≤ z 0 → x ≠ z → b.nonlinear j x z ≤ nonlin j)
    (paid : ∀ j, ∀ h : ℝ^2, h ≠ 0 → rate * energyThreshold ≤
    -(b.damping P j + b.gapDamping P j h) * energyThreshold - b.linear j - nonlin j)
    (hcl : 0 ≤ P.spatialRate)
    (hv : b.IsVelocityBound P Y₂)
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ farRegion Y₂) (hz : z ∈ farRegion Y₂)
    (hxz₀ : x 0 ≤ z 0) (hxz : x ≠ z) (base : Bool) :
    rate * energyThreshold ≤
      -P.holderDampingCoefficient j (if base then x else z) x z * energyThreshold -
        P.linearHolderBound A v j base x z energyThreshold - b.nonlinear j x z := by
  have hE : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  have hp : (if base then x else z) ∈ farRegion Y₂ := by split_ifs <;> assumption
  have hd := mul_le_mul_of_nonneg_right (holderDampingCoefficient_le hcl hv j hp hx hz hxz) hE.le
  have hl := linear j x hx z hz hxz₀ hxz base
  have hn := nonlinear j x hx z hz hxz₀ hxz
  have hm := paid j (x - z) (sub_ne_zero.mpr hxz)
  linarith

/-- The old separate exterior bounds imply the joint hypothesis, with base `x` also on ties. -/
theorem of_separate {nonlin : Fin 3 → ℝ} (linear : ∀ j, ∀ x ∈ farRegion Y₂, ∀ z ∈ farRegion Y₂,
    x 0 ≤ z 0 → x ≠ z → ∀ base,
    P.linearHolderBound A v j base x z energyThreshold ≤ b.linear j)
    (nonlinear : ∀ j, ∀ x ∈ farRegion Y₂, ∀ z ∈ farRegion Y₂,
      x 0 ≤ z 0 → x ≠ z → b.nonlinear j x z ≤ nonlin j)
    (paid : ∀ j, ∀ h : ℝ^2, h ≠ 0 → rate * energyThreshold ≤
    -(b.damping P j + b.gapDamping P j h) * energyThreshold - b.linear j - nonlin j)
    (hcl : 0 ≤ P.spatialRate)
    (hv : b.IsVelocityBound P Y₂) : FarPairCertificates P A v b rate Y₂ :=
  ⟨fun j _ hx _ hz hord hne ↦ holder_le linear nonlinear paid hcl hv j hx hz hord hne true⟩

end FarPairCertificates

end Boussinesq.BoundaryBlowup
