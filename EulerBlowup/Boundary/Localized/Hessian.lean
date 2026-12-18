/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.Gradient
public import PDE.Fluid.Incompressible.HalfPlane.WeightedStreamBounds
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.ProductGradient
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarSingularIntegral
import PDE.FDeriv.Laplacian.Product
import PDE.FDeriv.Calculus
import PDE.FDeriv.Reflection.Coordinate
import PDE.FDeriv.PartialDeriv.Energy
import PDE.Spaces.Sobolev.Boundary.Geometry.HalfSpace

/-!
# Second derivatives of the localized stream function (Part I, Proposition 6.7)

## Motivation

The velocity gradient is made of second derivatives of the stream function. How far is the
Hessian of the stream function of the cylinder, near the wall, from the Hessian of the
half-plane potential of the same source, and how far is its mixed derivative at the origin from
the strain functional of the half-plane? (step 2 of the Euler outline, the elliptic estimates;
question `bb-euler`)

## The idea

Chen and Hou, Part I, Proposition 6.7, compare the Hessian of the localized weighted stream
function `φ† χ₂` with the Hessian of the half-plane Green potential `(-Δ)⁻¹Ω†` on the disc
`|x| ≤ R₂/2`, `R₂ = 1/(16 C_l)`. By the localized equation (6.19) and the Green representation,

```text
φ† χ₂ = G[Ω†] - G[Z₁,₂] - G[Z₂,₂]
```

on the closed upper half-plane, so the difference is minus the Hessian of `G[Z₁,₂] + G[Z₂,₂]`.
This module proves the estimates of the paper's proof, conditional on the gradient bound of
Proposition 6.6 (`|∇φ†(x)| ≤ B min(|x|, |x|^{1-β})` for `|x| ≤ 2R₂`, a hypothesis of the
conditional form), and then Proposition 6.7 itself:

* `Z₁,₂` vanishes on the disc of radius `R₂`, so at `|x| ≤ R₂/2` the second derivatives of
  `G[Z₁,₂]` are absolutely convergent kernel integrals over `|x - y| ≥ R₂/2`, bounded by
  `B R₂^{-β} ≲ B C_l^β` (`abs_secondPartialDeriv_greenPotential_commutatorSource_le`);
* `Z₂,₂ = (3/4)(C_l²/r²) φ† χ₂` vanishes on the wall, so its odd extension is `C¹` and
  Lipschitz with the local constant `|∇Z₂,₂| ≲ B C_l^{1+β}`; the principal value is split at
  `|x - y| = |x|/2` (the singular integral of `PlanarSingularIntegral`), the near part uses the
  cancellation of the kernel on the full disc, and the far part `|K(x - y)| ≤ 8/|y|²` with
  `|Z₂,₂| ≤ 3 C_l² B |y|^{2-β}` (`abs_secondPartialDeriv_greenPotential_potentialSource_le`);
  the paper's display for the region `Q₃` needs `∫_{Q₃} |Z₂,₂|`, not `|∫_{Q₃} Z₂,₂|`;
* (6.30): `∂_xy φ†(0) = ∂_xy φ(0)` (`mixedDeriv_weightedStream_zero`; besides `r(0) = 1` this
  uses `∂₀φ(0) = 0` on the wall), and the mixed derivative of `φ† χ₂ = G[F]` at the origin is the
  coefficient `c_F = (4/π) ∫_{ℝ²₊₊} y₀ y₁ |y|⁻⁴ F(y) dy` of Lemma 6.5, so
  `∂_xy φ†(0) - c_{Ω†} = -c_{Z₁,₂} - c_{Z₂,₂}`, both `≲ B C_l^β`
  (`abs_mixedDeriv_weightedStream_sub_le`). The paper's `∂_xy(-Δ)⁻¹Ω†(0)` is read as `c_{Ω†}`,
  which equals `-strainAtOrigin Ω†`; no second derivative of `G[Ω†]` at the wall is needed.

## Main results

* `exists_hessian_localizedStream_sub_le`: Part I, Proposition 6.7. For `α > 0` and `0 < β < 1`
  there are `ν < 1/32` and `C` such that for **all** supported rescaled streams with
  `C_l (1 + S) < ν` and `|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper half-plane, at every
  `x` with `x₁ > 0` and `|x| ≤ R₂/2` the potential `G[Ω†]` is `C²` and
  `|∇²(φ† χ₂)(x) - ∇²G[Ω†](x)| ≤ C C_l^β M`; and (6.30): `∂_xy φ†(0) = ∂_xy φ(0)` and
  `|∂_xy φ†(0) - c_{Ω†}| ≤ C C_l^β M`.
* `exists_hessian_bound_of_gradient_bound`: the same with `C C_l^β (B + M)` when the gradient
  bound of Proposition 6.6 holds with a constant `B` (all such streams and constants). The
  proposition is its corollary.
* `hessian_localizedStream_sub_eq`: at interior points `|x| ≤ R₂/2` the Hessians of `φ† χ₂` and
  of `G[Ω†]` differ by `-∇²(G[Z₁,₂] + G[Z₂,₂])`.
* `abs_secondPartialDeriv_greenPotential_commutatorSource_le`,
  `abs_secondPartialDeriv_greenPotential_potentialSource_le`: the second derivatives of
  `G[Z₁,₂]` and of `G[Z₂,₂]` at interior points are at most a constant times `B C_l^β`.
* `abs_potentialSource_le`, `norm_fderiv_potentialSource_le`, `abs_commutatorSource_le`,
  `potentialSource_boundary`: `|Z₂,₂| ≤ 3 C_l² B |y|^{2-β}`, `|∇Z₂,₂| ≤ 30 B C_l^{1+β}` on the
  half-disc of radius `R₂`, `|Z₁,₂| ≲ B C_l^β`, and `Z₂,₂ = 0` on the wall.
* `mixedDeriv_weightedStream_zero`, `abs_mixedDeriv_weightedStream_sub_le`: the two parts of
  (6.30).
* `abs_secondPartialDeriv_greenPotential_le`: second derivatives of a Green potential at a
  point of the open half-plane are bounded by principal values of the Hessian kernel plus
  `2 |f(x)|` (all `C¹` compactly supported `f` that are `C²` at the point).
* `secondPartialDeriv_congr`: second partial derivatives at a point depend only on the germ
  (all functions).

## Relations

The localized quantities and the Green representation are in `Localized/Setting.lean`, and
Proposition 6.6 (`exists_norm_fderiv_weightedStream_le`) in `Localized/Gradient.lean`. The
Hessian kernel, its principal values and the coefficient `mixedCoefficient` of Lemma 6.5 are in
PDEAtlas.

`Localized/Correction.lean` uses Proposition 6.7 for the Hessian bound of `φ†` in
Proposition 6.9, and `Velocity/MainTerms.lean` uses it and `mixedDeriv_weightedStream_zero` for
(6.43). `secondPartialDeriv_congr` is used in `Velocity/` and `Stability/` wherever a function
is replaced by another one with the same germ.

## What stays open

Nothing in this module. The threshold `ν` and the constant `C` are not computed. The estimate is
for interior points `|x| ≤ R₂/2` of the open half-plane; second derivatives of `G[Ω†]` at the
wall are not used.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Proposition 6.7, (6.30)-(6.32).
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric MeasureTheory GreenFunction SobolevSpace IncompressibleFlow
open PotentialTheory.Planar
open scoped Topology

open PDE (norm_partialDeriv_le_norm_fderiv partialDeriv_comp_coord partialDeriv_congr_nhds
  partialDeriv_partialDeriv_comm_at secondPartialDeriv_add secondPartialDeriv_mul)

open PDE (norm_fderiv_le_sum_norm_partialDeriv partialDeriv_mul)

open SobolevSpace.HalfSpace (closure_upper_two)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### Principal values and second derivatives of Green potentials -/

/-- A principal value whose truncations are eventually bounded by `P` is bounded by `P`. -/
private theorem abs_le_of_hasPrincipalValueAt {U : Set (ℝ^2)} {K : ℝ^2 → ℝ^2 → ℝ} {f : ℝ^2 → ℝ}
    {x : ℝ^2} {v P : ℝ} (hv : PDE.Analysis.HasPrincipalValueAt U K f x v)
    (hP : ∀ᶠ ε : ℝ in 𝓝[>] 0, |PDE.Analysis.principalValueTruncation U K f x ε| ≤ P) :
    |v| ≤ P :=
  le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hv.2) hP

/-- A function vanishing on `S \ T`, dominated on `S ∩ T` by `g` with `∫⁻_T g ≤ P`, has
`|∫_S F| ≤ P`. -/
private theorem abs_setIntegral_le_of_support {S T : Set (ℝ^2)} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {F g : ℝ^2 → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hF0 : ∀ y ∈ S, y ∉ T → F y = 0) (hle : ∀ y ∈ S ∩ T, |F y| ≤ g y)
    (hg : ∫⁻ y in T, ENNReal.ofReal (g y) ≤ ENNReal.ofReal P) : |∫ y in S, F y| ≤ P := by
  have heq : ∫ y in S, F y = ∫ y in S ∩ T, F y := by
    rw [← setIntegral_indicator hT]
    refine setIntegral_congr_fun hS fun y hy ↦ ?_
    by_cases hyT : y ∈ T
    · rw [indicator_of_mem hyT]
    · rw [indicator_of_notMem hyT, hF0 y hy hyT]
  rw [heq]
  exact abs_setIntegral_le_of_lintegral_le (hS.inter hT) inter_subset_right hP hle hg

/-- **Second derivatives of a Green potential from principal values.** Let `f` be `C¹` with
compact support and `C²` at a point `x` of the open upper half-plane, and let the principal
values of `hessianKernel 0 j` against the odd extension of `f` at `x` be bounded by `P`. Then
every second derivative of the Green potential at `x` is bounded by `P/π + 2|f(x)|`. -/
theorem abs_secondPartialDeriv_greenPotential_le {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {x : ℝ^2} (hx : 0 < x 1) (hfx : ContDiffAt ℝ 2 f x)
    {v : Fin 2 → ℝ} {P : ℝ}
    (hv : ∀ j : Fin 2, PDE.Analysis.HasPrincipalValueAt univ
      (fun x y ↦ hessianKernel 0 j (x - y)) (oddHalfSpaceExtension f) x (v j))
    (hP : ∀ j, |v j| ≤ P) (i j : Fin 2) :
    |(∂[i] (∂[j] (halfSpaceGreenPotential f))) x| ≤ P / Real.pi + 2 * |f x| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hloc := halfSpaceGreenPotential_local_poisson hf.continuous hc hx hfx
  have hbd : x ∉ HalfSpace.boundary 2 := fun h ↦ by
    have : x 1 = 0 := h
    linarith
  have hcont := continuousAt_oddHalfSpaceExtension hf.continuous hbd
  have hWx : oddHalfSpaceExtension f x = f x := oddHalfSpaceExtension_eqOn f hx
  have hPV (k : Fin 2) := hasPrincipalValueAt_partialDeriv_partialDeriv_zero k hf hc hcont
  have h00 : (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (halfSpaceGreenPotential f))) x =
      v 0 / Real.pi - f x / 2 := by
    have h := (hPV 0).unique (hv 0)
    rw [hWx] at h
    simp only [↓reduceIte] at h
    field_simp
    linarith
  have h10 : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (halfSpaceGreenPotential f))) x =
      v 1 / Real.pi := by
    have h := (hPV 1).unique (hv 1)
    simp only [zero_ne_one, ↓reduceIte, add_zero] at h
    field_simp
    linarith
  have h01 : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (halfSpaceGreenPotential f))) x =
      v 1 / Real.pi := by
    rw [← h10]
    exact partialDeriv_partialDeriv_comm_at 0 1 hloc.1
  have h11 : (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] (halfSpaceGreenPotential f))) x =
      -f x - (v 0 / Real.pi - f x / 2) := by
    have h := hloc.2
    unfold laplacian at h
    rw [Fin.sum_univ_two] at h
    change -((∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (halfSpaceGreenPotential f))) x +
      (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] (halfSpaceGreenPotential f))) x) = f x at h
    rw [h00] at h
    linarith
  have hv0 : |v 0 / Real.pi| ≤ P / Real.pi := by
    rw [abs_div, abs_of_pos hpi]
    exact div_le_div_of_nonneg_right (hP 0) hpi.le
  have hv1 : |v 1 / Real.pi| ≤ P / Real.pi := by
    rw [abs_div, abs_of_pos hpi]
    exact div_le_div_of_nonneg_right (hP 1) hpi.le
  have hfx0 := abs_nonneg (f x)
  have hf2 : |f x / 2| = |f x| / 2 := by rw [abs_div, abs_two]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [h00]
    calc |v 0 / Real.pi - f x / 2| ≤ |v 0 / Real.pi| + |f x / 2| := abs_sub _ _
      _ ≤ P / Real.pi + 2 * |f x| := by linarith [hf2]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [h01]; linarith
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [h10]; linarith
  · simp only [Fin.isValue, Fin.mk_one]
    rw [h11]
    calc |-f x - (v 0 / Real.pi - f x / 2)| = |v 0 / Real.pi + f x / 2| := by
          rw [← abs_neg]; ring_nf
      _ ≤ |v 0 / Real.pi| + |f x / 2| := abs_add_le _ _
      _ ≤ P / Real.pi + 2 * |f x| := by linarith [hf2]

/-! ### Geometry of the second cutoff -/

/-- `C_l R₂ = 1/16`. -/
private theorem mul_cutoffRadius_two {c : ℝ} (hc : 0 < c) : c * cutoffRadius c 2 = 1 / 16 := by
  rw [mul_cutoffRadius hc.ne']; norm_num

/-- Moving powers of the scale into a dimensionless product:
`c^a t^b = c^(a-b) (c t)^b` for `c > 0`, `t ≥ 0`. -/
private theorem rpow_mul_rpow_eq_rpow_mul {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (a b : ℝ) :
    c ^ a * t ^ b = c ^ (a - b) * (c * t) ^ b := by
  rw [Real.mul_rpow hc.le ht, ← mul_assoc, ← Real.rpow_add hc]
  ring_nf

/-- A dimensionless product at most one has its powers of positive exponent at most one. -/
private theorem rpow_le_one_of_mul_le {c t b : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hct : c * t ≤ 1)
    (hb : 0 ≤ b) : (c * t) ^ b ≤ 1 :=
  Real.rpow_le_one (mul_nonneg hc.le ht) hct hb

/-- `c^a (k R₂)^b ≤ c^(a-b)` for `0 ≤ k ≤ 16` and `b ≥ 0`. -/
private theorem rpow_mul_rpow_cutoffRadius_le {c k a b : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (hk16 : k ≤ 16)
    (hb : 0 ≤ b) : c ^ a * (k * cutoffRadius c 2) ^ b ≤ c ^ (a - b) := by
  have hR := cutoffRadius_pos hc 2
  rw [rpow_mul_rpow_eq_rpow_mul hc (mul_nonneg hk hR.le)]
  have hct : c * (k * cutoffRadius c 2) ≤ 1 := by
    have h := mul_cutoffRadius_two hc
    nlinarith
  have := rpow_le_one_of_mul_le hc (mul_nonneg hk hR.le) hct hb
  have hpos : 0 < c ^ (a - b) := Real.rpow_pos_of_pos hc _
  nlinarith

/-- `R₂⁻¹ = 16 C_l`. -/
private theorem inv_cutoffRadius_two (c : ℝ) : (cutoffRadius c 2)⁻¹ = 16 * c := by
  unfold cutoffRadius; rw [inv_inv]; norm_num

/-- `c² (k R₂)^b ≤ c^(2-b)` for `0 ≤ k ≤ 16` and `b ≥ 0`. -/
private theorem sq_mul_rpow_cutoffRadius_le {c k b : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (hk16 : k ≤ 16)
    (hb : 0 ≤ b) : c ^ (2 : ℝ) * (k * cutoffRadius c 2) ^ b ≤ c ^ ((2 : ℝ) - b) := by
  have hR := cutoffRadius_pos hc 2
  rw [rpow_mul_rpow_eq_rpow_mul hc (mul_nonneg hk hR.le)]
  have hct : c * (k * cutoffRadius c 2) ≤ 1 := by
    have h := mul_cutoffRadius_two hc
    nlinarith
  have := rpow_le_one_of_mul_le hc (mul_nonneg hk hR.le) hct hb
  have hpos : 0 < c ^ ((2 : ℝ) - b) := Real.rpow_pos_of_pos hc _
  nlinarith

/-- Points of the closed disc of radius `2R₂` lie in the disc of radius `1/C_l`. -/
private theorem norm_lt_inv_of_le_two_mul_cutoffRadius {c : ℝ} (hc : 0 < c) {y : ℝ^2}
    (hy : ‖y‖ ≤ 2 * cutoffRadius c 2) : ‖y‖ < 1 / c := by
  have h := two_mul_cutoffRadius_le hc (by norm_num : 1 ≤ 2)
  have : 1 / (2 * c) < 1 / c := by
    rw [div_lt_div_iff₀ (by positivity) hc]; linarith
  linarith

/-- On the closed upper half-plane within the disc of radius `2R₂`, `r ≥ 1/2`. -/
private theorem half_le_radius {c : ℝ} (hc : 0 < c) {y : ℝ^2} (hy : ‖y‖ ≤ 2 * cutoffRadius c 2) :
    1 / 2 ≤ radius c y := by
  have h := two_mul_cutoffRadius_le hc (by norm_num : 1 ≤ 2)
  have h1 : y 1 ≤ ‖y‖ := by
    have : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
    linarith [le_abs_self (y 1)]
  have : c * y 1 ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  have h2 : c * (1 / (2 * c)) = 1 / 2 := by field_simp
  unfold radius
  linarith

/-! ### Bounds from the gradient bound of Proposition 6.6 -/

section Bounds

variable {c S β B : ℝ} {ω φ : ℝ^2 → ℝ}

/-- `φ†` is differentiable on the closed disc of radius `2R₂`. -/
private theorem differentiableAt_weightedStream (hS : IsSupportedRescaledStream c S ω φ) {y : ℝ^2}
    (hy : ‖y‖ ≤ 2 * cutoffRadius c 2) : DifferentiableAt ℝ (weightedStream c φ) y := by
  have hy' : y ∈ ball (0 : ℝ^2) (1 / c) := by
    simpa using norm_lt_inv_of_le_two_mul_cutoffRadius hS.scale_pos hy
  exact ((contDiffOn_weightedStream hS.scale_pos hS.stream.contDiff).contDiffAt
    (isOpen_ball.mem_nhds hy')).differentiableAt (by norm_num)

/-- The gradient bound gives `|∇φ†(y)| ≤ B |y|^(1-β)` on the closed upper half-disc of radius
`2R₂`. -/
private theorem norm_fderiv_weightedStream_le_rpow (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {y : ℝ^2}
    (hy : 0 ≤ y 1) (hyR : ‖y‖ ≤ 2 * cutoffRadius c 2) :
    ‖fderiv ℝ (weightedStream c φ) y‖ ≤ B * ‖y‖ ^ (1 - β) :=
  (hgrad y hy hyR).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB)

/-- **The stream bound** `|φ†(y)| ≤ B |y|^(2-β)` on the closed upper half-disc of radius `2R₂`,
from the gradient bound and `φ†(0) = 0`. -/
private theorem abs_weightedStream_le_rpow_of_gradient (hS : IsSupportedRescaledStream c S ω φ)
    (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {y : ℝ^2}
    (hy : 0 ≤ y 1) (hyR : ‖y‖ ≤ 2 * cutoffRadius c 2) :
    |weightedStream c φ y| ≤ B * ‖y‖ ^ (2 - β) := by
  have hmem : y ∈ closedBall (0 : ℝ^2) ‖y‖ ∩ {z | 0 ≤ z 1} := ⟨by simp, hy⟩
  have hsub : ∀ z ∈ closedBall (0 : ℝ^2) ‖y‖ ∩ {z | 0 ≤ z 1}, ‖z‖ ≤ ‖y‖ := fun z hz ↦ by
    simpa using hz.1
  have h := abs_le_of_norm_fderiv_le_halfDisc (B := B * ‖y‖ ^ (1 - β))
    (fun z hz ↦ differentiableAt_weightedStream hS ((hsub z hz).trans hyR))
    (weightedStream_zero hS.stream)
    (fun z hz ↦ (norm_fderiv_weightedStream_le_rpow hB hgrad hz.2
      ((hsub z hz).trans hyR)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hsub z hz) (by linarith)) hB)) hmem
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · have hy0 : y = 0 := norm_eq_zero.mp h0.symm
    rw [hy0, weightedStream_zero hS.stream, abs_zero]
    positivity
  · calc |weightedStream c φ y| ≤ B * ‖y‖ ^ (1 - β) * ‖y‖ := h
      _ = B * ‖y‖ ^ (2 - β) := by
        rw [mul_assoc, ← Real.rpow_add_one hpos.ne']
        ring_nf

/-- The partial derivatives of `φ†` are bounded by `B |y|^(1-β)` there. -/
private theorem abs_partialDeriv_weightedStream_le (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {y : ℝ^2}
    (hy : 0 ≤ y 1) (hyR : ‖y‖ ≤ 2 * cutoffRadius c 2) (j : Fin 2) :
    |(∂[j] (weightedStream c φ)) y| ≤ B * ‖y‖ ^ (1 - β) := by
  rw [← Real.norm_eq_abs]
  exact (norm_partialDeriv_le_norm_fderiv j _ y).trans
    (norm_fderiv_weightedStream_le_rpow hB hgrad hy hyR)

/-- **The potential source on the closed upper half-plane**:
`|Z₂,₂(y)| ≤ 3 C_l² B |y|^(2-β)`. -/
theorem abs_potentialSource_le (hS : IsSupportedRescaledStream c S ω φ) (hβ1 : β < 1)
    (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {y : ℝ^2}
    (hy : 0 ≤ y 1) : |potentialSource c 2 φ y| ≤ 3 * c ^ 2 * B * ‖y‖ ^ (2 - β) := by
  have hc := hS.scale_pos
  by_cases hyR : ‖y‖ < 2 * cutoffRadius c 2
  · have hr := half_le_radius hc hyR.le
    have hφ := abs_weightedStream_le_rpow_of_gradient hS hβ1 hB hgrad hy hyR.le
    have hχ0 := localCutoff_nonneg c 2 y
    have hχ1 := localCutoff_le_one c 2 y
    have hA : 3 / 4 * c ^ 2 / radius c y ^ 2 ≤ 3 * c ^ 2 := by
      have hr2 : 1 / 4 ≤ radius c y ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg c)]
    have hA0 : 0 ≤ 3 / 4 * c ^ 2 / radius c y ^ 2 := by positivity
    unfold potentialSource
    rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hχ0]
    have hpow : 0 ≤ ‖y‖ ^ (2 - β) := Real.rpow_nonneg (norm_nonneg _) _
    calc 3 / 4 * c ^ 2 / radius c y ^ 2 * |weightedStream c φ y| * localCutoff c 2 y
        ≤ 3 * c ^ 2 * (B * ‖y‖ ^ (2 - β)) * 1 := by
          apply mul_le_mul (mul_le_mul hA hφ (abs_nonneg _) (by positivity)) hχ1 hχ0
          positivity
      _ = 3 * c ^ 2 * B * ‖y‖ ^ (2 - β) := by ring
  · rw [potentialSource_eq_zero hc φ (not_lt.mp hyR), abs_zero]
    positivity

/-- The potential source vanishes on the wall. -/
theorem potentialSource_boundary (hS : IsSupportedRescaledStream c S ω φ) {y : ℝ^2}
    (hy : y 1 = 0) : potentialSource c 2 φ y = 0 := by
  simp [potentialSource, weightedStream, hS.stream.boundary y (Or.inl hy)]


/-- The odd reflection of `Z₂,₂` across the wall is its odd extension. -/
private theorem oddReflection_potentialSource_eq (hS : IsSupportedRescaledStream c S ω φ) :
    PDE.Common.oddReflection 1 (potentialSource c 2 φ) =
      oddHalfSpaceExtension (potentialSource c 2 φ) := by
  funext y
  unfold oddHalfSpaceExtension
  rcases lt_trichotomy (y 1) 0 with hy | hy | hy
  · have hu : y ∉ HalfSpace.upper 2 := fun h ↦ by
      have : 0 < y 1 := h
      linarith
    have hl : y ∈ HalfSpace.lower 2 := hy
    rw [PDE.Common.oddReflection_of_neg 1 _ hy, Pi.sub_apply, indicator_of_notMem hu,
      indicator_of_mem hl, reflect_two_eq_coordinateReflection_one]
    ring
  · have hu : y ∉ HalfSpace.upper 2 := fun h ↦ by
      have : 0 < y 1 := h
      linarith
    have hl : y ∉ HalfSpace.lower 2 := fun h ↦ by
      have : y 1 < 0 := h
      linarith
    rw [PDE.Common.oddReflection_of_nonneg 1 _ hy.ge, Pi.sub_apply, indicator_of_notMem hu,
      indicator_of_notMem hl, potentialSource_boundary hS hy]
    ring
  · have hu : y ∈ HalfSpace.upper 2 := hy
    have hl : y ∉ HalfSpace.lower 2 := fun h ↦ by
      have : y 1 < 0 := h
      linarith
    rw [PDE.Common.oddReflection_of_nonneg 1 _ hy.le, Pi.sub_apply, indicator_of_mem hu,
      indicator_of_notMem hl]
    ring

/-- The odd reflection of `Z₂,₂` is `C¹`. -/
private theorem contDiff_oddReflection_potentialSource (hS : IsSupportedRescaledStream c S ω φ) :
    ContDiff ℝ 1 (PDE.Common.oddReflection 1 (potentialSource c 2 φ)) :=
  PDE.Common.contDiff_one_oddReflection
    ((contDiff_potentialSource hS.scale_pos (by norm_num) hS.stream.contDiff).of_le
      (by norm_num)) fun y hy ↦ potentialSource_boundary hS hy

/-- The odd reflection of `Z₂,₂` vanishes outside the open disc of radius `2R₂`. -/
private theorem oddReflection_potentialSource_eq_zero (hS : IsSupportedRescaledStream c S ω φ)
    {y : ℝ^2} (hy : 2 * cutoffRadius c 2 ≤ ‖y‖) :
    PDE.Common.oddReflection 1 (potentialSource c 2 φ) y = 0 := by
  have hc := hS.scale_pos
  rcases le_or_gt 0 (y 1) with h | h
  · rw [PDE.Common.oddReflection_of_nonneg 1 _ h, potentialSource_eq_zero hc φ hy]
  · rw [PDE.Common.oddReflection_of_neg 1 _ h, potentialSource_eq_zero hc φ
      (by rwa [PDE.Common.norm_coordinateReflection]), neg_zero]

/-- The odd reflection of `Z₂,₂` is bounded by `3 C_l² B |y|^(2-β)` on the plane. -/
private theorem abs_oddReflection_potentialSource_le (hS : IsSupportedRescaledStream c S ω φ)
    (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) (y : ℝ^2) :
    |PDE.Common.oddReflection 1 (potentialSource c 2 φ) y| ≤
      3 * c ^ 2 * B * ‖y‖ ^ (2 - β) := by
  rcases le_or_gt 0 (y 1) with h | h
  · rw [PDE.Common.oddReflection_of_nonneg 1 _ h]
    exact abs_potentialSource_le hS hβ1 hB hgrad h
  · rw [PDE.Common.oddReflection_of_neg 1 _ h, abs_neg]
    have h1 : 0 ≤ (𝐑 1 y) 1 := by
      rw [PDE.Common.coordinateReflection_apply_same]; linarith
    have := abs_potentialSource_le hS hβ1 hB hgrad h1
    rwa [PDE.Common.norm_coordinateReflection] at this

/-- The odd reflection of `Z₂,₂` has compact support. -/
private theorem hasCompactSupport_oddReflection_potentialSource
    (hS : IsSupportedRescaledStream c S ω φ) :
    HasCompactSupport (PDE.Common.oddReflection 1 (potentialSource c 2 φ)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) (2 * cutoffRadius c 2)) ?_
  intro y hy
  simp only [mem_closedBall, dist_zero_right, not_le] at hy
  exact oddReflection_potentialSource_eq_zero hS hy.le

/-- The derivative of `t ↦ (3/4) C_l² (1 - C_l t)⁻²` is `(3/2) C_l³ (1 - C_l t)⁻³`. -/
private theorem hasDerivAt_potentialCoefficient {c t : ℝ} (ht : 1 - c * t ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 3 / 4 * c ^ 2 * ((1 - c * t) ^ 2)⁻¹)
      (3 / 2 * c ^ 3 / (1 - c * t) ^ 3) t := by
  have hu : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub 1
  have h2 := (hasDerivAt_pow 2 (1 - c * t)).comp t hu
  have hne : ((fun x : ℝ ↦ x ^ 2) ∘ fun t : ℝ ↦ 1 - c * t) t ≠ 0 := by
    simp only [Function.comp]; exact pow_ne_zero 2 ht
  have h := (h2.inv hne).const_mul (3 / 4 * c ^ 2)
  convert h using 1
  · funext y
    simp only [Pi.inv_apply, Function.comp_apply]
  · simp only [Function.comp_apply]
    field_simp
    ring

/-- The bound `(3/2) C_l³ (1 - C_l t)⁻³ ≤ 12 C_l³` where `1 - C_l t ≥ 1/2`. -/
private theorem potentialCoefficient_deriv_le {c t : ℝ} (hc : 0 < c) (ht : 1 / 2 ≤ 1 - c * t) :
    |3 / 2 * c ^ 3 / (1 - c * t) ^ 3| ≤ 12 * c ^ 3 := by
  have hu0 : 0 < 1 - c * t := by linarith
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have hu3 : 1 / 8 ≤ (1 - c * t) ^ 3 := by
    have : (1 / 2 : ℝ) ^ 3 ≤ (1 - c * t) ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
  nlinarith [pow_pos hc 3]

/-- `c³ R₂^(2-β) ≤ c^(1+β)` for `β < 1`. -/
private theorem cube_mul_rpow_cutoffRadius_le {c β : ℝ} (hc : 0 < c) (hβ1 : β < 1) :
    c ^ 3 * cutoffRadius c 2 ^ (2 - β) ≤ c ^ (1 + β) := by
  have h := sq_mul_rpow_cutoffRadius_le hc zero_le_one (by norm_num) (b := 2 - β) (by linarith)
  rw [one_mul, Real.rpow_two] at h
  have h2 : (2 : ℝ) - (2 - β) = β := by ring
  rw [h2] at h
  have : c ^ (1 + β) = c * c ^ β := by rw [Real.rpow_add hc, Real.rpow_one]
  rw [this, pow_succ, mul_comm (c ^ 2) c, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hc.le

/-- `c² R₂^(1-β) ≤ c^(1+β)` for `β < 1`. -/
private theorem sq_mul_rpow_cutoffRadius_one_sub_le {c β : ℝ} (hc : 0 < c) (hβ1 : β < 1) :
    c ^ 2 * cutoffRadius c 2 ^ (1 - β) ≤ c ^ (1 + β) := by
  have h := sq_mul_rpow_cutoffRadius_le hc zero_le_one (by norm_num) (b := 1 - β) (by linarith)
  rw [one_mul, Real.rpow_two] at h
  have h2 : (2 : ℝ) - (1 - β) = 1 + β := by ring
  rwa [h2] at h

/-- **The gradient of `Z₂,₂`** on the closed upper half-disc of radius `R₂`:
`|∇Z₂,₂| ≤ 30 B C_l^(1+β)`. -/
theorem norm_fderiv_potentialSource_le (hS : IsSupportedRescaledStream c S ω φ)
    (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {z : ℝ^2}
    (hz : 0 ≤ z 1) (hzR : ‖z‖ < cutoffRadius c 2) :
    ‖fderiv ℝ (potentialSource c 2 φ) z‖ ≤ 30 * B * c ^ (1 + β) := by
  have hc := hS.scale_pos
  have hR := cutoffRadius_pos hc 2
  have hz2 : ‖z‖ ≤ 2 * cutoffRadius c 2 := by linarith
  have hr := half_le_radius hc hz2
  set g : ℝ → ℝ := fun t ↦ 3 / 4 * c ^ 2 * ((1 - c * t) ^ 2)⁻¹ with hg_def
  set A : ℝ^2 → ℝ := fun y ↦ g (y 1) with hA_def
  have hloc : potentialSource c 2 φ =ᶠ[𝓝 z] fun y ↦ A y * weightedStream c φ y := by
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℝ^2) (cutoffRadius c 2) by
      simpa using hzR)] with y hy
    have : localCutoff c 2 y = 1 := localCutoff_eq_one hc (by simpa using (mem_ball_zero_iff.mp
      hy).le)
    simp only [potentialSource, this, mul_one, A, g, radius, div_eq_mul_inv]
  have hr1 : 1 / 2 ≤ 1 - c * z 1 := by unfold radius at hr; linarith
  have hd := hasDerivAt_potentialCoefficient (c := c) (t := z 1) (by linarith)
  have hdle := potentialCoefficient_deriv_le hc hr1
  have hproj : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 1) z :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hAdiff : DifferentiableAt ℝ A z :=
    DifferentiableAt.comp (f := fun y : ℝ^2 ↦ y 1) (g := g) z hd.differentiableAt hproj
  have hpartA : ∀ j : Fin 2, |(∂[j] A) z| ≤ 12 * c ^ 3 := by
    intro j
    rw [partialDeriv_comp_coord j 1 hd.differentiableAt, hd.deriv, smul_eq_mul]
    by_cases hj : j = 1
    · simp only [hj, ↓reduceIte, one_mul]; exact hdle
    · simp only [hj, ↓reduceIte, zero_mul, abs_zero]; positivity
  have hA0 : 0 ≤ A z := by simp only [A, g]; positivity
  have hA3 : A z ≤ 3 * c ^ 2 := by
    have hr2 : 1 / 4 ≤ (1 - c * z 1) ^ 2 := by nlinarith
    simp only [A, g, ← div_eq_mul_inv]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg c)]
  have hφd := differentiableAt_weightedStream hS hz2
  have hpart : ∀ j : Fin 2, |(∂[j] (potentialSource c 2 φ)) z| ≤ 15 * B * c ^ (1 + β) := by
    intro j
    rw [partialDeriv_congr_nhds j hloc, partialDeriv_mul hAdiff hφd]
    have h1 := hpartA j
    have h2 := abs_weightedStream_le_rpow_of_gradient hS hβ1 hB hgrad hz hz2
    have h3 := abs_partialDeriv_weightedStream_le hB hgrad hz hz2 j
    have hp1 : ‖z‖ ^ (2 - β) ≤ cutoffRadius c 2 ^ (2 - β) :=
      Real.rpow_le_rpow (norm_nonneg _) hzR.le (by linarith)
    have hp2 : ‖z‖ ^ (1 - β) ≤ cutoffRadius c 2 ^ (1 - β) :=
      Real.rpow_le_rpow (norm_nonneg _) hzR.le (by linarith)
    have hk1 := cube_mul_rpow_cutoffRadius_le hc hβ1
    have hk2 := sq_mul_rpow_cutoffRadius_one_sub_le hc hβ1
    calc |(∂[j] A) z * weightedStream c φ z + A z * (∂[j] (weightedStream c φ)) z|
        ≤ |(∂[j] A) z| * |weightedStream c φ z| + A z * |(∂[j] (weightedStream c φ)) z| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hA0]
      _ ≤ 12 * c ^ 3 * (B * cutoffRadius c 2 ^ (2 - β)) +
          3 * c ^ 2 * (B * cutoffRadius c 2 ^ (1 - β)) :=
          add_le_add (mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hp1 hB))
            (abs_nonneg _) (by positivity))
            (mul_le_mul hA3 (h3.trans (mul_le_mul_of_nonneg_left hp2 hB)) (abs_nonneg _)
              (by positivity))
      _ = 12 * B * (c ^ 3 * cutoffRadius c 2 ^ (2 - β)) +
          3 * B * (c ^ 2 * cutoffRadius c 2 ^ (1 - β)) := by ring
      _ ≤ 12 * B * c ^ (1 + β) + 3 * B * c ^ (1 + β) := by gcongr
      _ = 15 * B * c ^ (1 + β) := by ring
  calc ‖fderiv ℝ (potentialSource c 2 φ) z‖
      ≤ |(∂[(0 : Fin 2)] (potentialSource c 2 φ)) z| +
          |(∂[(1 : Fin 2)] (potentialSource c 2 φ)) z| :=
        (norm_fderiv_le_sum_norm_partialDeriv _ _).trans_eq (Fin.sum_univ_two _)
    _ ≤ 15 * B * c ^ (1 + β) + 15 * B * c ^ (1 + β) := add_le_add (hpart 0) (hpart 1)
    _ = 30 * B * c ^ (1 + β) := by ring


/-- `C_l² (2R₂)^(2-β) ≤ C_l^β`. -/
private theorem sq_mul_rpow_two_cutoffRadius_le (hc : 0 < c) (hβ1 : β < 1) :
    c ^ 2 * (2 * cutoffRadius c 2) ^ (2 - β) ≤ c ^ β := by
  have h := sq_mul_rpow_cutoffRadius_le hc (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
    (b := 2 - β) (by linarith)
  rwa [Real.rpow_two, show (2 : ℝ) - (2 - β) = β by ring] at h

/-- `C_l² |y|^(2-β) ≤ C_l^β` on the disc of radius `2R₂`. -/
private theorem sq_mul_rpow_le_of_norm_le {y : ℝ^2} (hc : 0 < c) (hβ1 : β < 1)
    (hy : ‖y‖ ≤ 2 * cutoffRadius c 2) : c ^ 2 * ‖y‖ ^ (2 - β) ≤ c ^ β :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hy (by linarith))
    (sq_nonneg c)).trans (sq_mul_rpow_two_cutoffRadius_le hc hβ1)

/-- The gradient of the odd reflection of `Z₂,₂` on the open disc of radius `R₂`:
`|∇W| ≤ 60 B C_l^(1+β)`. -/
private theorem norm_fderiv_oddReflection_potentialSource_le
    (hS : IsSupportedRescaledStream c S ω φ)
    (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {z : ℝ^2}
    (hzR : ‖z‖ < cutoffRadius c 2) :
    ‖fderiv ℝ (PDE.Common.oddReflection 1 (potentialSource c 2 φ)) z‖ ≤
      60 * B * c ^ (1 + β) := by
  have hc := hS.scale_pos
  have hZd : Differentiable ℝ (potentialSource c 2 φ) :=
    ((contDiff_potentialSource hc (by norm_num) hS.stream.contDiff).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  have hb : ∀ y : ℝ^2, y 1 = 0 → potentialSource c 2 φ y = 0 :=
    fun y hy ↦ potentialSource_boundary hS hy
  have h30 : 0 ≤ 30 * B * c ^ (1 + β) := by positivity
  rcases le_or_gt 0 (z 1) with h | h
  · rw [(PDE.Common.hasFDerivAt_oddReflection_of_nonneg hZd hb h).fderiv]
    exact (norm_fderiv_potentialSource_le hS hβ1 hB hgrad h hzR).trans (by linarith)
  · have hRz : 0 ≤ (𝐑 1 z) 1 := by
      rw [PDE.Common.coordinateReflection_apply_same]; linarith
    have hRzR : ‖𝐑 1 z‖ < cutoffRadius c 2 := by
      rwa [PDE.Common.norm_coordinateReflection]
    have hD := norm_fderiv_potentialSource_le hS hβ1 hB hgrad hRz hRzR
    have h0 := PDE.Common.partialDeriv_oddReflection_of_neg (hZd (𝐑 1 z)) h 0
    have h1 := PDE.Common.partialDeriv_oddReflection_of_neg (hZd (𝐑 1 z)) h 1
    simp only [zero_ne_one, ↓reduceIte] at h0 h1
    calc ‖fderiv ℝ (PDE.Common.oddReflection 1 (potentialSource c 2 φ)) z‖
        ≤ |(∂[(0 : Fin 2)] (PDE.Common.oddReflection 1 (potentialSource c 2 φ))) z| +
            |(∂[(1 : Fin 2)] (PDE.Common.oddReflection 1 (potentialSource c 2 φ))) z| :=
          (norm_fderiv_le_sum_norm_partialDeriv _ _).trans_eq (Fin.sum_univ_two _)
      _ = ‖(∂[(0 : Fin 2)] (potentialSource c 2 φ)) (𝐑 1 z)‖ +
            ‖(∂[(1 : Fin 2)] (potentialSource c 2 φ)) (𝐑 1 z)‖ := by
          rw [h0, h1, abs_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (potentialSource c 2 φ) (𝐑 1 z)‖ +
            ‖fderiv ℝ (potentialSource c 2 φ) (𝐑 1 z)‖ :=
          add_le_add (norm_partialDeriv_le_norm_fderiv _ _ _)
            (norm_partialDeriv_le_norm_fderiv _ _ _)
      _ ≤ 60 * B * c ^ (1 + β) := by linarith

/-- **The local Lipschitz bound** of the odd reflection of `Z₂,₂` on the disc `B(x, |x|/2)`,
`|x| ≤ R₂/2`, across the wall. -/
private theorem abs_oddReflection_potentialSource_sub_le (hS : IsSupportedRescaledStream c S ω φ)
    (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {x y : ℝ^2}
    (hxR : ‖x‖ ≤ cutoffRadius c 2 / 2) (hy : y ∈ ball x (‖x‖ / 2)) :
    |PDE.Common.oddReflection 1 (potentialSource c 2 φ) y -
        PDE.Common.oddReflection 1 (potentialSource c 2 φ) x| ≤
      60 * B * c ^ (1 + β) * ‖y - x‖ := by
  have hR := cutoffRadius_pos hS.scale_pos 2
  have hρ : 0 < ‖x‖ / 2 := (dist_nonneg).trans_lt (mem_ball.mp hy)
  have hsub : ∀ z ∈ ball x (‖x‖ / 2), ‖z‖ < cutoffRadius c 2 := by
    intro z hz
    have hzx : ‖z - x‖ < ‖x‖ / 2 := by simpa [dist_eq_norm] using mem_ball.mp hz
    have := norm_le_norm_add_norm_sub' z x
    linarith
  have hWd := (contDiff_oddReflection_potentialSource hS).differentiable one_ne_zero
  have h := (convex_ball x (‖x‖ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hWd z)
    (fun z hz ↦ norm_fderiv_oddReflection_potentialSource_le hS hβ1 hB hgrad (hsub z hz))
    (mem_ball_self hρ) hy
  rwa [Real.norm_eq_abs] at h

/-- The odd reflection of `Z₂,₂` is Lipschitz on the plane. -/
private theorem exists_lipschitz_oddReflection_potentialSource
    (hS : IsSupportedRescaledStream c S ω φ) :
    ∃ L : ℝ, ∀ y z : ℝ^2, |PDE.Common.oddReflection 1 (potentialSource c 2 φ) y -
      PDE.Common.oddReflection 1 (potentialSource c 2 φ) z| ≤ L * ‖y - z‖ ^ (1 : ℝ) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_oddReflection_potentialSource hS)
    (contDiff_oddReflection_potentialSource hS) (by norm_num)
  refine ⟨K, fun y z ↦ ?_⟩
  rw [Real.rpow_one, ← Real.dist_eq, ← dist_eq_norm]
  exact hK.dist_le_mul y z

/-- Outside the disc `B(x, |x|/2)` one has `|x - y| ≥ |y|/4`. -/
private theorem norm_div_four_le_norm_sub {x y : ℝ^2} (hy : y ∉ ball x (‖x‖ / 2)) :
    ‖y‖ / 4 ≤ ‖x - y‖ := by
  have h1 : ‖x‖ / 2 ≤ ‖x - y‖ := by
    rw [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
    exact hy
  have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le y x
  rcases le_total ‖y‖ (2 * ‖x‖) with h | h <;> linarith [norm_nonneg y]

/-- **The singular integral of `Z₂,₂`**: for `0 < |x| ≤ R₂/2`,
`|T_{K₀ⱼ} W(x)| ≤ 30π B C_l^(1+β) |x| + 48π C_l² B (2R₂)^(2-β)/(2-β)`. -/
private theorem abs_singularIntegral_oddReflection_potentialSource_le
    (hS : IsSupportedRescaledStream c S ω φ) (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) (j : Fin 2)
    {x : ℝ^2} (hx0 : x ≠ 0) (hxR : ‖x‖ ≤ cutoffRadius c 2 / 2) :
    |singularIntegral (hessianKernel 0 j)
        (PDE.Common.oddReflection 1 (potentialSource c 2 φ)) x| ≤
      Real.pi * (60 * B * c ^ (1 + β)) * (‖x‖ / 2) +
        24 * c ^ 2 * B * (2 * Real.pi * (2 * cutoffRadius c 2) ^ (2 - β) / (2 - β)) := by
  set W := PDE.Common.oddReflection 1 (potentialSource c 2 φ) with hW_def
  have hc := hS.scale_pos
  have hR := cutoffRadius_pos hc 2
  obtain ⟨L, hL⟩ := exists_lipschitz_oddReflection_potentialSource hS
  have hWint : Integrable W := (contDiff_oddReflection_potentialSource hS).continuous
    |>.integrable_of_hasCompactSupport (hasCompactSupport_oddReflection_potentialSource hS)
  have hρ : 0 < ‖x‖ / 2 := by have := norm_pos_iff.mpr hx0; linarith
  rw [(isSingularKernel_hessianKernel 0 j).singularIntegral_eq one_pos hWint hL x hρ]
  set L₀ := 60 * B * c ^ (1 + β) with hL₀
  have hL₀0 : 0 ≤ L₀ := by positivity
  have hball : |∫ y in ball x (‖x‖ / 2), hessianKernel 0 j (x - y) * (W y - W x)| ≤
      Real.pi * L₀ * (‖x‖ / 2) := by
    have h := abs_setIntegral_le_of_lintegral_le (measurableSet_ball (x := x) (ε := ‖x‖ / 2))
      subset_rfl (F := fun y ↦ hessianKernel 0 j (x - y) * (W y - W x))
      (g := fun y ↦ L₀ / 2 * ‖x - y‖ ^ ((1 : ℝ) - 2)) (B := L₀ / 2 * (2 * Real.pi * (‖x‖ / 2)))
      (by positivity) ?_ (le_of_eq (lintegral_ball_sub_inv (by positivity) hρ.le x))
    · calc _ ≤ L₀ / 2 * (2 * Real.pi * (‖x‖ / 2)) := h
        _ = Real.pi * L₀ * (‖x‖ / 2) := by ring
    · intro y hy
      by_cases hxy : x - y = 0
      · have : y = x := (sub_eq_zero.mp hxy).symm
        rw [this, sub_self (W x), mul_zero, abs_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
        have hK := abs_hessianKernel_le 0 j (x - y)
        have hWl := abs_oddReflection_potentialSource_sub_le hS hβ1 hB hgrad hxR hy
        rw [← hL₀, norm_sub_rev y x] at hWl
        rw [abs_mul, show ((1 : ℝ) - 2) = -1 by norm_num, Real.rpow_neg_one]
        calc |hessianKernel 0 j (x - y)| * |W y - W x| ≤ 1 / (2 * ‖x - y‖ ^ 2) *
              (L₀ * ‖x - y‖) := mul_le_mul hK hWl (abs_nonneg _) (by positivity)
          _ = L₀ / 2 * ‖x - y‖⁻¹ := by field_simp
  have hcomp : |∫ y in (ball x (‖x‖ / 2))ᶜ, hessianKernel 0 j (x - y) * W y| ≤
      24 * c ^ 2 * B * (2 * Real.pi * (2 * cutoffRadius c 2) ^ (2 - β) / (2 - β)) := by
    have h2β : 0 < 2 - β := by linarith
    refine abs_setIntegral_le_of_support measurableSet_ball.compl
      (measurableSet_ball (x := (0 : ℝ^2)) (ε := 2 * cutoffRadius c 2))
      (g := fun y ↦ 24 * c ^ 2 * B * ‖y‖ ^ ((2 - β) - 2))
      (mul_nonneg (by positivity) (div_nonneg (by positivity) h2β.le)) ?_ ?_
      (le_of_eq (lintegral_ball_zero_rpow (by positivity) (by positivity) (by linarith)))
    · intro y _ hyT
      have : 2 * cutoffRadius c 2 ≤ ‖y‖ := by simpa using hyT
      rw [hW_def, oddReflection_potentialSource_eq_zero hS this, mul_zero]
    · intro y ⟨hyS, _⟩
      have hWy := abs_oddReflection_potentialSource_le hS hβ1 hB hgrad y
      by_cases hy0 : y = 0
      · have : W y = 0 := by
          rw [hy0] at hWy ⊢
          have h0 : ‖(0 : ℝ^2)‖ ^ (2 - β) = 0 := by
            rw [norm_zero, Real.zero_rpow (by linarith)]
          rw [h0, mul_zero] at hWy
          exact abs_nonpos_iff.mp hWy
        rw [this, mul_zero, abs_zero]
        positivity
      · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have h4 := norm_div_four_le_norm_sub hyS
        have hxy : 0 < ‖x - y‖ := by linarith
        have hK : |hessianKernel 0 j (x - y)| ≤ 8 / ‖y‖ ^ 2 := by
          refine (abs_hessianKernel_le 0 j (x - y)).trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        rw [abs_mul, Real.rpow_sub hyn, Real.rpow_two]
        calc |hessianKernel 0 j (x - y)| * |W y| ≤ 8 / ‖y‖ ^ 2 *
              (3 * c ^ 2 * B * ‖y‖ ^ (2 - β)) := mul_le_mul hK hWy (abs_nonneg _) (by positivity)
          _ = 24 * c ^ 2 * B * (‖y‖ ^ (2 - β) / ‖y‖ ^ 2) := by ring
  exact (abs_add_le _ _).trans (add_le_add hball hcomp)

/-- **The second derivatives of `G[Z₂,₂]`** at interior points `|x| ≤ R₂/2`:
`|∂ᵢ∂ⱼ G[Z₂,₂](x)| ≤ 55 B C_l^β`. -/
theorem abs_secondPartialDeriv_greenPotential_potentialSource_le
    (hS : IsSupportedRescaledStream c S ω φ) (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {x : ℝ^2}
    (hx : 0 < x 1) (hxR : ‖x‖ ≤ cutoffRadius c 2 / 2) (i j : Fin 2) :
    |(∂[i] (∂[j] (halfSpaceGreenPotential (potentialSource c 2 φ)))) x| ≤ 55 * B * c ^ β := by
  have hc := hS.scale_pos
  have hR := cutoffRadius_pos hc 2
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hZ2 := contDiff_potentialSource hc (by norm_num : 1 ≤ 2) hS.stream.contDiff
  obtain ⟨L, hL⟩ := exists_lipschitz_oddReflection_potentialSource hS
  have hWint : Integrable (PDE.Common.oddReflection 1 (potentialSource c 2 φ)) :=
    (contDiff_oddReflection_potentialSource hS).continuous
    |>.integrable_of_hasCompactSupport (hasCompactSupport_oddReflection_potentialSource hS)
  set P := Real.pi * (60 * B * c ^ (1 + β)) * (‖x‖ / 2) +
    24 * c ^ 2 * B * (2 * Real.pi * (2 * cutoffRadius c 2) ^ (2 - β) / (2 - β)) with hP
  have hv : ∀ k : Fin 2, PDE.Analysis.HasPrincipalValueAt univ
      (fun x y ↦ hessianKernel 0 k (x - y)) (oddHalfSpaceExtension (potentialSource c 2 φ)) x
      (singularIntegral (hessianKernel 0 k)
        (PDE.Common.oddReflection 1 (potentialSource c 2 φ)) x) := by
    intro k
    rw [← oddReflection_potentialSource_eq hS]
    exact hasPrincipalValueAt_singularIntegral 0 k one_pos hWint hL x
  have h := abs_secondPartialDeriv_greenPotential_le (hZ2.of_le (by norm_num))
    (hasCompactSupport_potentialSource hc φ) hx hZ2.contDiffAt hv
    (fun k ↦ abs_singularIntegral_oddReflection_potentialSource_le hS hβ1 hB hgrad k hx0 hxR)
    i j
  refine h.trans ?_
  have hpi := Real.pi_pos
  have hx2 : ‖x‖ ≤ 2 * cutoffRadius c 2 := by linarith
  have hZx := abs_potentialSource_le hS hβ1 hB hgrad hx.le
  have hk := sq_mul_rpow_le_of_norm_le hc hβ1 hx2
  have hk2 := sq_mul_rpow_two_cutoffRadius_le hc hβ1
  have hcR := mul_cutoffRadius_two hc
  have h1 : c ^ (1 + β) * ‖x‖ ≤ c ^ β / 32 := by
    rw [Real.rpow_add hc, Real.rpow_one]
    have : c * ‖x‖ ≤ 1 / 32 := by nlinarith
    nlinarith [Real.rpow_pos_of_pos hc β]
  have h2 : (2 * cutoffRadius c 2) ^ (2 - β) / (2 - β) ≤ (2 * cutoffRadius c 2) ^ (2 - β) :=
    div_le_self (Real.rpow_nonneg (by positivity) _) (by linarith)
  have hcβ : 0 ≤ c ^ β := (Real.rpow_pos_of_pos hc β).le
  calc P / Real.pi + 2 * |potentialSource c 2 φ x|
      = 30 * B * (c ^ (1 + β) * ‖x‖) +
          48 * B * (c ^ 2 * ((2 * cutoffRadius c 2) ^ (2 - β) / (2 - β))) +
          2 * |potentialSource c 2 φ x| := by
        rw [hP]; field_simp; ring
    _ ≤ 30 * B * (c ^ β / 32) + 48 * B * c ^ β + 2 * (3 * B * (c ^ 2 * ‖x‖ ^ (2 - β))) := by
        gcongr
        · exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg c)).trans hk2
        · linarith [hZx]
    _ ≤ 55 * B * c ^ β := by nlinarith


/-- **The commutator source** `Z₁,₂ = 2 ∇φ†·∇χ₂ + φ† Δχ₂` on the closed upper half-plane:
`|Z₁,₂| ≤ (64 C₁ + 256 C₂) B C_l^β`, where `C₁`, `C₂` bound the first derivatives and the
Laplacian of the cutoff at the scale `R₂`. -/
theorem abs_commutatorSource_le (hS : IsSupportedRescaledStream c S ω φ) (hβ1 : β < 1)
    (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {C₁ C₂ : ℝ}
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ (i : Fin 2) (x : ℝ^2), |(∂[i] (localCutoff c 2)) x| ≤ C₁ * (cutoffRadius c 2)⁻¹)
    (hC₂ : ∀ x : ℝ^2, |laplacian (localCutoff c 2) x| ≤ C₂ * (cutoffRadius c 2)⁻¹ ^ 2)
    {y : ℝ^2} (hy : 0 ≤ y 1) :
    |commutatorSource c 2 φ y| ≤ (64 * C₁ + 256 * C₂) * B * c ^ β := by
  have hc := hS.scale_pos
  have hR := cutoffRadius_pos hc 2
  have hcβ : 0 ≤ c ^ β := (Real.rpow_pos_of_pos hc β).le
  by_cases hyR : cutoffRadius c 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * cutoffRadius c 2
  · obtain ⟨hy1, hy2⟩ := hyR
    have hinv := inv_cutoffRadius_two c
    have k1 : c ^ (1 : ℝ) * (2 * cutoffRadius c 2) ^ (1 - β) ≤ c ^ β := by
      have := rpow_mul_rpow_cutoffRadius_le (a := 1) hc (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num) (b := 1 - β) (by linarith)
      rwa [show (1 : ℝ) - (1 - β) = β by ring] at this
    rw [Real.rpow_one] at k1
    have k2 := sq_mul_rpow_two_cutoffRadius_le hc hβ1
    have hp1 : ‖y‖ ^ (1 - β) ≤ (2 * cutoffRadius c 2) ^ (1 - β) :=
      Real.rpow_le_rpow (norm_nonneg _) hy2 (by linarith)
    have hp2 : ‖y‖ ^ (2 - β) ≤ (2 * cutoffRadius c 2) ^ (2 - β) :=
      Real.rpow_le_rpow (norm_nonneg _) hy2 (by linarith)
    have hterm : ∀ j : Fin 2, |(∂[j] (weightedStream c φ)) y * (∂[j] (localCutoff c 2)) y| ≤
        16 * C₁ * B * c ^ β := by
      intro j
      rw [abs_mul]
      calc |(∂[j] (weightedStream c φ)) y| * |(∂[j] (localCutoff c 2)) y|
          ≤ (B * (2 * cutoffRadius c 2) ^ (1 - β)) * (C₁ * (16 * c)) := by
            rw [← hinv]
            exact mul_le_mul ((abs_partialDeriv_weightedStream_le hB hgrad hy hy2 j).trans
              (mul_le_mul_of_nonneg_left hp1 hB)) (hC₁ j y) (abs_nonneg _) (by positivity)
        _ = 16 * C₁ * B * (c * (2 * cutoffRadius c 2) ^ (1 - β)) := by ring
        _ ≤ 16 * C₁ * B * c ^ β := by gcongr
    have hlap : |weightedStream c φ y * laplacian (localCutoff c 2) y| ≤ 256 * C₂ * B * c ^ β := by
      rw [abs_mul]
      calc |weightedStream c φ y| * |laplacian (localCutoff c 2) y|
          ≤ (B * (2 * cutoffRadius c 2) ^ (2 - β)) * (C₂ * (16 * c) ^ 2) := by
            rw [← hinv]
            exact mul_le_mul ((abs_weightedStream_le_rpow_of_gradient hS hβ1 hB hgrad hy hy2).trans
              (mul_le_mul_of_nonneg_left hp2 hB)) (hC₂ y) (abs_nonneg _) (by positivity)
        _ = 256 * C₂ * B * (c ^ 2 * (2 * cutoffRadius c 2) ^ (2 - β)) := by ring
        _ ≤ 256 * C₂ * B * c ^ β := by gcongr
    unfold commutatorSource
    rw [Fin.sum_univ_two]
    calc |2 * ((∂[(0 : Fin 2)] (weightedStream c φ)) y * (∂[(0 : Fin 2)] (localCutoff c 2)) y +
          (∂[(1 : Fin 2)] (weightedStream c φ)) y * (∂[(1 : Fin 2)] (localCutoff c 2)) y) +
          weightedStream c φ y * laplacian (localCutoff c 2) y|
        ≤ 2 * (|(∂[(0 : Fin 2)] (weightedStream c φ)) y * (∂[(0 : Fin 2)] (localCutoff c 2)) y| +
          |(∂[(1 : Fin 2)] (weightedStream c φ)) y * (∂[(1 : Fin 2)] (localCutoff c 2)) y|) +
          |weightedStream c φ y * laplacian (localCutoff c 2) y| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_two]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ 2 * (16 * C₁ * B * c ^ β + 16 * C₁ * B * c ^ β) + 256 * C₂ * B * c ^ β := by
          gcongr
          · exact hterm 0
          · exact hterm 1
      _ = (64 * C₁ + 256 * C₂) * B * c ^ β := by ring
  · rw [not_and_or, not_le, not_le] at hyR
    rw [commutatorSource_eq_zero hc φ hyR, abs_zero]
    positivity

/-- **The second derivatives of `G[Z₁,₂]`** at interior points `|x| ≤ R₂/2`:
`|∂ᵢ∂ⱼ G[Z₁,₂](x)| ≤ 18 (64 C₁ + 256 C₂) B C_l^β`. The source vanishes on the disc of
radius `R₂`, so the principal values are absolutely convergent integrals over `|x - y| ≥ R₂/2`. -/
theorem abs_secondPartialDeriv_greenPotential_commutatorSource_le
    (hS : IsSupportedRescaledStream c S ω φ) (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {C₁ C₂ : ℝ}
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ (i : Fin 2) (x : ℝ^2), |(∂[i] (localCutoff c 2)) x| ≤ C₁ * (cutoffRadius c 2)⁻¹)
    (hC₂ : ∀ x : ℝ^2, |laplacian (localCutoff c 2) x| ≤ C₂ * (cutoffRadius c 2)⁻¹ ^ 2)
    {x : ℝ^2} (hx : 0 < x 1) (hxR : ‖x‖ ≤ cutoffRadius c 2 / 2) (i j : Fin 2) :
    |(∂[i] (∂[j] (halfSpaceGreenPotential (commutatorSource c 2 φ)))) x| ≤
      18 * ((64 * C₁ + 256 * C₂) * B * c ^ β) := by
  have hc := hS.scale_pos
  have hR := cutoffRadius_pos hc 2
  set K := (64 * C₁ + 256 * C₂) * B * c ^ β with hK_def
  have hK0 : 0 ≤ K := by positivity
  have hZ1 := contDiff_commutatorSource hc (by norm_num : 1 ≤ 2) hS.stream.contDiff
  have hZc := hasCompactSupport_commutatorSource (i := 2) hc φ
  have hzero : ∀ y : ℝ^2, ‖y‖ < cutoffRadius c 2 → commutatorSource c 2 φ y = 0 :=
    fun y hy ↦ commutatorSource_eq_zero hc φ (Or.inl hy)
  have hxball : x ∈ ball (0 : ℝ^2) (cutoffRadius c 2) := by
    rw [mem_ball_zero_iff]; linarith
  have hloc : commutatorSource c 2 φ =ᶠ[𝓝 x] fun _ ↦ 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hxball) fun y hy ↦
      hzero y (mem_ball_zero_iff.mp hy)
  have hfx : ContDiffAt ℝ 2 (commutatorSource c 2 φ) x :=
    contDiffAt_const.congr_of_eventuallyEq hloc
  have hbd : x ∉ HalfSpace.boundary 2 := fun h ↦ by
    have : x 1 = 0 := h
    linarith
  have hcont := continuousAt_oddHalfSpaceExtension hZ1.continuous hbd
  -- the odd extension is bounded by `K` on the annulus and vanishes elsewhere
  set g : ℝ^2 → ℝ := fun y ↦
    if cutoffRadius c 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * cutoffRadius c 2 then K else 0 with hg_def
  have hgW : ∀ y, |oddHalfSpaceExtension (commutatorSource c 2 φ) y| ≤ g y := by
    refine abs_oddHalfSpaceExtension_le_of_forall (fun y hy ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · simp only [g]
      split_ifs with h
      · exact abs_commutatorSource_le hS hβ1 hB hgrad hC₁0 hC₂0 hC₁ hC₂ hy.le
      · rw [not_and_or, not_le, not_le] at h
        rw [commutatorSource_eq_zero hc φ h, abs_zero]
    · simp only [g, PDE.Common.norm_coordinateReflection]
    · simp only [g]; split_ifs <;> linarith
  -- the truncations are bounded by `18 π K`
  have htrunc : ∀ (k : Fin 2) (ε : ℝ), |PDE.Analysis.principalValueTruncation univ
      (fun x y ↦ hessianKernel 0 k (x - y)) (oddHalfSpaceExtension (commutatorSource c 2 φ)) x
        ε| ≤ 18 * Real.pi * K := by
    intro k ε
    unfold PDE.Analysis.principalValueTruncation
    have hmeas : MeasurableSet (univ ∩ {y : ℝ^2 | ε < ‖x - y‖}) :=
      MeasurableSet.univ.inter (measurableSet_lt measurable_const (by fun_prop))
    refine abs_setIntegral_le_of_support hmeas
      (measurableSet_ball (x := (0 : ℝ^2)) (ε := 3 * cutoffRadius c 2))
      (g := fun y ↦ 2 * (cutoffRadius c 2)⁻¹ ^ 2 * K * ‖y‖ ^ ((2 : ℝ) - 2)) (by positivity) ?_
      ?_ ?_
    · intro y _ hyT
      have hy3 : 3 * cutoffRadius c 2 ≤ ‖y‖ := by simpa using hyT
      have : g y = 0 := by
        simp only [g, ite_eq_right_iff]; intro h; linarith [h.2]
      have h0 := hgW y
      rw [this] at h0
      rw [abs_nonpos_iff.mp h0, mul_zero]
    · intro y _
      have h0 := hgW y
      rw [show ((2 : ℝ) - 2) = 0 by norm_num, Real.rpow_zero, mul_one, abs_mul]
      by_cases hyA : cutoffRadius c 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * cutoffRadius c 2
      · have hgy : g y = K := by
          simp only [g, ite_eq_left_iff]; intro h; exact absurd hyA h
        rw [hgy] at h0
        have hxy : cutoffRadius c 2 / 2 ≤ ‖x - y‖ := by
          have := norm_sub_norm_le y x
          rw [norm_sub_rev] at this
          linarith [hyA.1]
        have hn : 0 < ‖x - y‖ := by linarith
        have hKer : |hessianKernel 0 k (x - y)| ≤ 2 * (cutoffRadius c 2)⁻¹ ^ 2 := by
          refine (abs_hessianKernel_le 0 k (x - y)).trans ?_
          rw [inv_pow, div_le_iff₀ (mul_pos two_pos (pow_pos hn 2))]
          have : (cutoffRadius c 2) ^ 2 / 4 ≤ ‖x - y‖ ^ 2 := by nlinarith
          field_simp
          nlinarith
        exact mul_le_mul hKer h0 (abs_nonneg _) (by positivity)
      · have hgy : g y = 0 := by
          simp only [g, ite_eq_right_iff]; intro h; exact absurd h hyA
        rw [hgy] at h0
        rw [abs_nonpos_iff.mp h0, abs_zero, mul_zero]
        positivity
    · rw [lintegral_ball_zero_rpow (by positivity) (by positivity) (by norm_num)]
      apply le_of_eq
      congr 1
      rw [Real.rpow_two]
      field_simp
      ring
  have hv := fun k : Fin 2 ↦ hasPrincipalValueAt_partialDeriv_partialDeriv_zero k hZ1 hZc hcont
  have h := abs_secondPartialDeriv_greenPotential_le hZ1 hZc hx hfx hv
    (P := 18 * Real.pi * K) (fun k ↦ abs_le_of_hasPrincipalValueAt (hv k) ?_) i j
  · rw [hzero x (by linarith), abs_zero, mul_zero, add_zero] at h
    calc _ ≤ 18 * Real.pi * K / Real.pi := h
      _ = 18 * K := by field_simp
  · exact Filter.Eventually.of_forall fun ε ↦ htrunc k ε

end Bounds

/-! ### Second derivatives and the origin coefficient -/

/-- Second partial derivatives at a point depend only on the germ there. -/
theorem secondPartialDeriv_congr {f g : ℝ^2 → ℝ} {x : ℝ^2} (h : f =ᶠ[𝓝 x] g) (i j : Fin 2) :
    (∂[i] (∂[j] f)) x = (∂[i] (∂[j] g)) x := by
  have h1 : (∂[j] f) =ᶠ[𝓝 x] (∂[j] g) :=
    h.eventuallyEq_nhds.mono fun y hy ↦ partialDeriv_congr_nhds j hy
  exact partialDeriv_congr_nhds i h1

/-- Second partial derivatives of a sum of three `C²` germs add. -/
private theorem secondPartialDeriv_add_add {f g h : ℝ^2 → ℝ} {x : ℝ^2} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) (i j : Fin 2) :
    (∂[i] (∂[j] (fun y ↦ f y + g y + h y))) x =
      (∂[i] (∂[j] f)) x + (∂[i] (∂[j] g)) x + (∂[i] (∂[j] h)) x := by
  have h1 := secondPartialDeriv_add i j (hf.add hg) hh
  have h2 := secondPartialDeriv_add i j hf hg
  exact h1.trans (congrArg (· + _) h2)

/-- A bound `|f(y)| ≤ M₀ |y|^a` on the open upper half-plane with `f = 0` for `|y| ≥ ρ` gives the
weighted bound `|f(y)| (|y|^(-α') + |y|^β) ≤ M₀ (ρ^(a-α') + ρ^(a+β))` for `α' ≤ a`, `β ≥ 0`. -/
private theorem abs_mul_weight_le_of_pow {f : ℝ^2 → ℝ} {M₀ a α' β ρ : ℝ} (hM₀ : 0 ≤ M₀)
    (ha : α' ≤ a)
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hpow : ∀ y : ℝ^2, 0 < y 1 → |f y| ≤ M₀ * ‖y‖ ^ a)
    (hsupp : ∀ y : ℝ^2, 0 < y 1 → ρ ≤ ‖y‖ → f y = 0) :
    ∀ y : ℝ^2, 0 < y 1 → |f y| * (‖y‖ ^ (-α') + ‖y‖ ^ β) ≤ M₀ * (ρ ^ (a - α') + ρ ^ (a + β)) := by
  intro y hy
  have hRHS : 0 ≤ M₀ * (ρ ^ (a - α') + ρ ^ (a + β)) := by positivity
  by_cases hyρ : ρ ≤ ‖y‖
  · rw [hsupp y hy hyρ, abs_zero, zero_mul]; exact hRHS
  · have hyρ' : ‖y‖ ≤ ρ := (not_le.mp hyρ).le
    have hpos : 0 < ‖y‖ := by
      have : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
      rw [abs_of_pos hy] at this; linarith
    calc |f y| * (‖y‖ ^ (-α') + ‖y‖ ^ β) ≤ M₀ * ‖y‖ ^ a * (‖y‖ ^ (-α') + ‖y‖ ^ β) :=
          mul_le_mul_of_nonneg_right (hpow y hy) (by positivity)
      _ = M₀ * (‖y‖ ^ (a - α') + ‖y‖ ^ (a + β)) := by
          rw [Real.rpow_add hpos, sub_eq_add_neg, Real.rpow_add hpos]; ring
      _ ≤ M₀ * (ρ ^ (a - α') + ρ ^ (a + β)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (Real.rpow_le_rpow (norm_nonneg _) hyρ' (by linarith))
            (Real.rpow_le_rpow (norm_nonneg _) hyρ' (by linarith))) hM₀

section Main

variable {c S β B : ℝ} {ω φ : ℝ^2 → ℝ}

/-- **The interior Hessian of the localized stream** (the first estimate of Part I,
Proposition 6.7): at interior points `|x| ≤ R₂/2` the Green potential `G[Ω†]` is `C²` and the
second derivatives of `φ† χ₂` and of `G[Ω†]` differ by `-∂ᵢ∂ⱼ(G[Z₁,₂] + G[Z₂,₂])`. -/
theorem hessian_localizedStream_sub_eq (hS : IsSupportedRescaledStream c S ω φ)
    (hSR : S ≤ cutoffRadius c 2) {x : ℝ^2} (hx : 0 < x 1) (hxR : ‖x‖ ≤ cutoffRadius c 2 / 2) :
    ContDiffAt ℝ 2 (halfSpaceGreenPotential (weightedVorticity c ω)) x ∧
      ∀ i j : Fin 2,
        (∂[i] (∂[j] (fun y ↦ weightedStream c φ y * localCutoff c 2 y))) x -
            (∂[i] (∂[j] (halfSpaceGreenPotential (weightedVorticity c ω)))) x =
          -((∂[i] (∂[j] (halfSpaceGreenPotential (commutatorSource c 2 φ)))) x +
            (∂[i] (∂[j] (halfSpaceGreenPotential (potentialSource c 2 φ)))) x) := by
  have hc := hS.scale_pos
  have hR := cutoffRadius_pos hc 2
  have hZ1 := contDiff_commutatorSource hc (by norm_num : 1 ≤ 2) hS.stream.contDiff
  have hZ2 := contDiff_potentialSource hc (by norm_num : 1 ≤ 2) hS.stream.contDiff
  have hxball : x ∈ ball (0 : ℝ^2) (cutoffRadius c 2) := by
    rw [mem_ball_zero_iff]; linarith
  have hloc1 : commutatorSource c 2 φ =ᶠ[𝓝 x] fun _ ↦ 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hxball) fun y hy ↦
      commutatorSource_eq_zero hc φ (Or.inl (mem_ball_zero_iff.mp hy))
  have hG1 := (halfSpaceGreenPotential_local_poisson hZ1.continuous
    (hasCompactSupport_commutatorSource hc φ) hx
    (contDiffAt_const.congr_of_eventuallyEq hloc1)).1
  have hG2 := (halfSpaceGreenPotential_local_poisson hZ2.continuous
    (hasCompactSupport_potentialSource hc φ) hx hZ2.contDiffAt).1
  have hu := (contDiff_localizedStream hc (by norm_num : 1 ≤ 2) hS.stream.contDiff).contDiffAt
    (x := x)
  have hGeq := halfSpaceGreenPotential_weightedVorticity_eq hS hSR
  have hsplit := localizedStream_eqOn_sub hc (by norm_num : 1 ≤ 2) hS.stream hS.continuous
  have hev : halfSpaceGreenPotential (weightedVorticity c ω) =ᶠ[𝓝 x] fun y ↦
      weightedStream c φ y * localCutoff c 2 y +
        halfSpaceGreenPotential (commutatorSource c 2 φ) y +
        halfSpaceGreenPotential (potentialSource c 2 φ) y := by
    have hopen : IsOpen (HalfSpace.upper 2) := HalfSpace.isOpen_upper 2
    filter_upwards [hopen.mem_nhds hx] with y hy
    have := hsplit (subset_closure hy)
    rw [hGeq]
    simp only at this
    linarith
  refine ⟨((hu.add hG1).add hG2).congr_of_eventuallyEq hev, fun i j ↦ ?_⟩
  rw [secondPartialDeriv_congr hev i j, secondPartialDeriv_add_add hu hG1 hG2 i j]
  ring

/-- **Part I (6.30), first identity**: `∂₀∂₁φ†(0) = ∂₀∂₁φ(0)`, since `r(0) = 1`, `∂₀r = 0`,
`φ(0) = 0` and `∂₀φ(0) = 0` on the wall. -/
theorem mixedDeriv_weightedStream_zero (hS : IsSupportedRescaledStream c S ω φ) :
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 := by
  have hr : 0 < radius c 0 := by simp [radius]
  have h := secondPartialDeriv_mul 0 1 hS.stream.contDiff.contDiffAt
    (contDiffAt_integratingFactor hr)
  have hq0 : integratingFactor c 0 = 1 := by simp [integratingFactor, radius]
  have hdq := partialDeriv_integratingFactor hr 0
  simp only [zero_ne_one, ↓reduceIte] at hdq
  have hφ0 : φ 0 = 0 := hS.stream.boundary 0 (Or.inl (by simp))
  have hvan : PDE.Common.VanishesOnCoordinateHyperplane (1 : Fin 2) φ :=
    fun y hy ↦ hS.stream.boundary y (Or.inl hy)
  have hd0 : (∂[(0 : Fin 2)] φ) 0 = 0 :=
    PDE.Common.VanishesOnCoordinateHyperplane.partialDeriv_eq_zero_of_ne (by decide) hvan
      (by simp [PDE.Common.coordinateHyperplane])
      (hS.stream.contDiff.differentiable (by norm_num) 0)
  change (∂[(0 : Fin 2)] (fun y ↦ (∂[(1 : Fin 2)] (fun z ↦ φ z * integratingFactor c z)) y))
    0 = _
  rw [h, hq0, hdq, hφ0, hd0]
  ring


/-- The coefficient of the potential source in `abs_mixedDeriv_weightedStream_sub_le`:
`|c_{Z₂}| ≤ 12 B C_l^β`. -/
private theorem abs_mixedCoefficient_potentialSource_le (hS : IsSupportedRescaledStream c S ω φ)
    (hβ1 : β < 1) (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) :
    |mixedCoefficient (potentialSource c 2 φ)| ≤ 12 * B * c ^ β := by
  have hc := hS.scale_pos
  have hR := cutoffRadius_pos hc 2
  have hpi := Real.pi_pos
  have hp3 : ∀ y : ℝ^2, 0 < y 1 → |potentialSource c 2 φ y| ≤ 3 * c ^ 2 * B * ‖y‖ ^ (2 - β) :=
    fun y hy ↦ abs_potentialSource_le hS hβ1 hB hgrad hy.le
  unfold mixedCoefficient
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
  have h2β : 0 < 2 - β := by linarith
  have hI : |∫ y in quadrant, hessianKernel 0 1 y * potentialSource c 2 φ y| ≤
      3 * c ^ 2 * B / 2 * (2 * Real.pi * (2 * cutoffRadius c 2) ^ (2 - β) / (2 - β)) := by
    refine abs_setIntegral_le_of_support measurableSet_quadrant
      (measurableSet_ball (x := (0 : ℝ^2)) (ε := 2 * cutoffRadius c 2))
      (g := fun y ↦ 3 * c ^ 2 * B / 2 * ‖y‖ ^ ((2 - β) - 2))
      (mul_nonneg (by positivity) (div_nonneg (by positivity) h2β.le)) ?_ ?_ ?_
    · intro y _ hyT
      rw [potentialSource_eq_zero hc φ (by simpa using hyT), mul_zero]
    · intro y ⟨hy, _⟩
      exact abs_hessianKernel_mul_le (by positivity) (hp3 y hy.2)
    · exact le_of_eq (lintegral_ball_zero_rpow (by positivity) (by positivity) h2β)
  have hk2 := sq_mul_rpow_two_cutoffRadius_le hc hβ1
  have hdiv : (2 * cutoffRadius c 2) ^ (2 - β) / (2 - β) ≤ (2 * cutoffRadius c 2) ^ (2 - β) :=
    div_le_self (Real.rpow_nonneg (by positivity) _) (by linarith)
  calc 4 / Real.pi * |∫ y in quadrant, hessianKernel 0 1 y * potentialSource c 2 φ y|
      ≤ 4 / Real.pi *
          (3 * c ^ 2 * B / 2 * (2 * Real.pi * (2 * cutoffRadius c 2) ^ (2 - β) / (2 - β))) := by
        gcongr
    _ = 12 * B * (c ^ 2 * ((2 * cutoffRadius c 2) ^ (2 - β) / (2 - β))) := by
        field_simp; ring
    _ ≤ 12 * B * c ^ β := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hdiv (sq_nonneg c)).trans hk2

/-- **Part I (6.30), the coefficient estimate.** With the gradient bound of Proposition 6.6,
`|∂₀∂₁φ†(0) - c_{Ω†}| ≤ 18 (64 C₁ + 256 C₂) B C_l^β + 12 B C_l^β`, where
`c_f = (4/π) ∫_{ℝ²₊₊} y₀ y₁ |y|⁻⁴ f(y) dy` is the coefficient of `x₀ x₁` in the Green potential
(the paper's `∂_xy(-Δ)⁻¹Ω†(0)`, equal to `-strainAtOrigin Ω†`). -/
theorem abs_mixedDeriv_weightedStream_sub_le {α M : ℝ} (hS : IsSupportedRescaledStream c S ω φ)
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 ≤ B)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) {C₁ C₂ : ℝ}
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ (i : Fin 2) (x : ℝ^2), |(∂[i] (localCutoff c 2)) x| ≤ C₁ * (cutoffRadius c 2)⁻¹)
    (hC₂ : ∀ x : ℝ^2, |laplacian (localCutoff c 2) x| ≤ C₂ * (cutoffRadius c 2)⁻¹ ^ 2)
    (hSR : S ≤ cutoffRadius c 2) :
    |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 -
        mixedCoefficient (weightedVorticity c ω)| ≤
      18 * ((64 * C₁ + 256 * C₂) * B * c ^ β) + 12 * B * c ^ β := by
  have hc := hS.scale_pos
  have hR := cutoffRadius_pos hc 2
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  set K := (64 * C₁ + 256 * C₂) * B * c ^ β with hK_def
  have hK0 : 0 ≤ K := by positivity
  have hZ1 := contDiff_commutatorSource hc (by norm_num : 1 ≤ 2) hS.stream.contDiff
  have hZ2 := contDiff_potentialSource hc (by norm_num : 1 ≤ 2) hS.stream.contDiff
  set a : ℝ^2 → ℝ := fun y ↦ localCutoff c 2 y * weightedVorticity c ω y with ha_def
  set F : ℝ^2 → ℝ := fun y ↦ a y - commutatorSource c 2 φ y - potentialSource c 2 φ y
    with hF_def
  have hFc : Continuous F :=
    ((continuous_localizedVorticity hS.continuous).sub hZ1.continuous).sub hZ2.continuous
  have hFcs : HasCompactSupport F :=
    ((hasCompactSupport_localizedVorticity hc ω).sub
      (hasCompactSupport_commutatorSource hc φ)).sub (hasCompactSupport_potentialSource hc φ)
  have hFodd : ∀ y : ℝ^2, 0 < y 1 → F (𝐑 0 y) = -F y := by
    intro y hy
    simp only [F, a]
    rw [localizedVorticity_coordinateReflection hS.odd hy.le,
      commutatorSource_coordinateReflection hc (by norm_num) hS.stream hy,
      potentialSource_coordinateReflection hS.stream hy.le]
    ring
  -- pointwise power bounds of the three pieces
  have hp1 : ∀ y : ℝ^2, 0 < y 1 → |a y| ≤ M * ‖y‖ ^ α := by
    intro y hy
    simp only [a]
    rw [abs_mul, abs_of_nonneg (localCutoff_nonneg c 2 y)]
    have h := abs_le_mul_rpow_of_weighted_le hM hy
    calc localCutoff c 2 y * |weightedVorticity c ω y| ≤ 1 * |weightedVorticity c ω y| :=
          mul_le_mul_of_nonneg_right (localCutoff_le_one c 2 y) (abs_nonneg _)
      _ ≤ M * ‖y‖ ^ α := by rw [one_mul]; exact h
  have hp2 : ∀ y : ℝ^2, 0 < y 1 → |commutatorSource c 2 φ y| ≤
      K / cutoffRadius c 2 * ‖y‖ ^ (1 : ℝ) := by
    intro y hy
    rw [Real.rpow_one]
    by_cases hyR : ‖y‖ < cutoffRadius c 2
    · rw [commutatorSource_eq_zero hc φ (Or.inl hyR), abs_zero]; positivity
    · have h := abs_commutatorSource_le hS hβ1 hB hgrad hC₁0 hC₂0 hC₁ hC₂ hy.le
      rw [← hK_def] at h
      calc |commutatorSource c 2 φ y| ≤ K := h
        _ ≤ K / cutoffRadius c 2 * ‖y‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hR]
          exact mul_le_mul_of_nonneg_left (not_lt.mp hyR) hK0
  have hp3 : ∀ y : ℝ^2, 0 < y 1 → |potentialSource c 2 φ y| ≤ 3 * c ^ 2 * B * ‖y‖ ^ (2 - β) :=
    fun y hy ↦ abs_potentialSource_le hS hβ1 hB hgrad hy.le
  have hs1 : ∀ y : ℝ^2, 0 < y 1 → 3 * cutoffRadius c 2 ≤ ‖y‖ → a y = 0 := by
    intro y _ hy
    simp only [a]; rw [localCutoff_eq_zero hc (by linarith), zero_mul]
  have hs2 : ∀ y : ℝ^2, 0 < y 1 → 3 * cutoffRadius c 2 ≤ ‖y‖ → commutatorSource c 2 φ y = 0 :=
    fun y _ hy ↦ commutatorSource_eq_zero hc φ (Or.inr (by linarith))
  have hs3 : ∀ y : ℝ^2, 0 < y 1 → 3 * cutoffRadius c 2 ≤ ‖y‖ → potentialSource c 2 φ y = 0 :=
    fun y _ hy ↦ potentialSource_eq_zero hc φ (by linarith)
  -- the weighted hypothesis of Lemma 6.5 for `F` with `α' = min α 1`
  set α' := min α 1 with hα'_def
  have hα' : 0 < α' := lt_min hα one_pos
  have hα'1 : α' ≤ 1 := min_le_right _ _
  have hw1 := abs_mul_weight_le_of_pow (β := β) hM0 (min_le_left α 1) hβ0.le hα.le
    (by positivity : (0 : ℝ) ≤ 3 * cutoffRadius c 2) hp1 hs1
  have hw2 := abs_mul_weight_le_of_pow (β := β) (by positivity : 0 ≤ K / cutoffRadius c 2)
    hα'1 hβ0.le zero_le_one (by positivity : (0 : ℝ) ≤ 3 * cutoffRadius c 2) hp2 hs2
  have hw3 := abs_mul_weight_le_of_pow (β := β) (by positivity : 0 ≤ 3 * c ^ 2 * B)
    (by linarith : α' ≤ 2 - β) hβ0.le (by linarith) (by positivity :
      (0 : ℝ) ≤ 3 * cutoffRadius c 2) hp3 hs3
  have hFM : ∀ y : ℝ^2, 0 < y 1 → |F y| * (‖y‖ ^ (-α') + ‖y‖ ^ β) ≤
      M * ((3 * cutoffRadius c 2) ^ (α - α') + (3 * cutoffRadius c 2) ^ (α + β)) +
      K / cutoffRadius c 2 * ((3 * cutoffRadius c 2) ^ (1 - α') +
        (3 * cutoffRadius c 2) ^ (1 + β)) +
      3 * c ^ 2 * B * ((3 * cutoffRadius c 2) ^ (2 - β - α') +
        (3 * cutoffRadius c 2) ^ (2 - β + β)) := by
    intro y hy
    have hwt : 0 ≤ ‖y‖ ^ (-α') + ‖y‖ ^ β := by positivity
    have hFy : |F y| ≤ |a y| + |commutatorSource c 2 φ y| + |potentialSource c 2 φ y| := by
      simp only [F]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    calc |F y| * (‖y‖ ^ (-α') + ‖y‖ ^ β)
        ≤ (|a y| + |commutatorSource c 2 φ y| + |potentialSource c 2 φ y|) *
            (‖y‖ ^ (-α') + ‖y‖ ^ β) := mul_le_mul_of_nonneg_right hFy hwt
      _ = |a y| * (‖y‖ ^ (-α') + ‖y‖ ^ β) +
            |commutatorSource c 2 φ y| * (‖y‖ ^ (-α') + ‖y‖ ^ β) +
            |potentialSource c 2 φ y| * (‖y‖ ^ (-α') + ‖y‖ ^ β) := by ring
      _ ≤ _ := add_le_add (add_le_add (hw1 y hy) (hw2 y hy)) (hw3 y hy)
  have hmix := (mixedDeriv_greenPotential_zero hFc hFcs hFodd hα' hβ0 hFM).1
  have hdG := hasFDerivAt_fderiv_greenPotential_zero hFc hFcs hFodd hα' hβ0 hFM
  -- `∂₀∂₁(φ† χ₂)(0) = ∂₀∂₁ G[F](0)`
  set u : ℝ^2 → ℝ := fun x ↦ weightedStream c φ x * localCutoff c 2 x with hu_def
  have hu2 : ContDiff ℝ 2 u := contDiff_localizedStream hc (by norm_num) hS.stream.contDiff
  have hFeq : EqOn u (halfSpaceGreenPotential F) (closure (HalfSpace.upper 2)) :=
    localizedStream_eqOn_greenPotential hc (by norm_num) hS.stream
  have hGd := differentiable_halfSpaceGreenPotential hFc hFcs
  have hEq1 : EqOn (∂[(1 : Fin 2)] u) (∂[(1 : Fin 2)] (halfSpaceGreenPotential F))
      (closure (HalfSpace.upper 2)) := by
    intro y hy
    have hy1 : 0 ≤ y 1 := by rw [closure_upper_two] at hy; exact hy
    unfold PDE.partialDeriv
    rw [fderiv_eq_of_eqOn_closure_upper hFeq hy1 (hu2.differentiable (by norm_num) y) (hGd y)]
  have hdu : DifferentiableAt ℝ (∂[(1 : Fin 2)] u) 0 := by
    have : ContDiff ℝ 1 (∂[(1 : Fin 2)] u) := hu2.partialDeriv 1
    exact this.differentiable one_ne_zero 0
  have hdGd : DifferentiableAt ℝ (∂[(1 : Fin 2)] (halfSpaceGreenPotential F)) 0 :=
    hdG.differentiableAt.clm_apply (differentiableAt_const _)
  have hfd := fderiv_eq_of_eqOn_closure_upper hEq1 (by simp) hdu hdGd
  have hu0 : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] u)) 0 = mixedCoefficient F := by
    rw [← hmix]
    exact congrArg (fun L ↦ L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) hfd
  have hφu : weightedStream c φ =ᶠ[𝓝 0] u := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with y hy
    simp only [u]
    rw [localCutoff_eq_one hc (mem_ball_zero_iff.mp hy).le, mul_one]
  rw [secondPartialDeriv_congr hφu 0 1, hu0]
  -- linearity of the coefficient
  have hi1 := integrableOn_hessianKernel_mul_quadrant_of_le
    (continuous_localizedVorticity hS.continuous) (hasCompactSupport_localizedVorticity hc ω)
    hα hM0 hp1
  have hi2 := integrableOn_hessianKernel_mul_quadrant_of_le hZ1.continuous
    (hasCompactSupport_commutatorSource hc φ) one_pos
    (by positivity : 0 ≤ K / cutoffRadius c 2) hp2
  have hi3 := integrableOn_hessianKernel_mul_quadrant_of_le hZ2.continuous
    (hasCompactSupport_potentialSource hc φ) (by linarith : 0 < 2 - β)
    (by positivity : 0 ≤ 3 * c ^ 2 * B) hp3
  have hlin : mixedCoefficient F = mixedCoefficient a -
      mixedCoefficient (commutatorSource c 2 φ) - mixedCoefficient (potentialSource c 2 φ) := by
    unfold mixedCoefficient
    have : (∫ y in quadrant, hessianKernel 0 1 y * F y) =
        (∫ y in quadrant, hessianKernel 0 1 y * a y) -
          (∫ y in quadrant, hessianKernel 0 1 y * commutatorSource c 2 φ y) -
          (∫ y in quadrant, hessianKernel 0 1 y * potentialSource c 2 φ y) := by
      have hfun : (fun y ↦ hessianKernel 0 1 y * F y) = fun y ↦
          (hessianKernel 0 1 y * a y - hessianKernel 0 1 y * commutatorSource c 2 φ y) -
            hessianKernel 0 1 y * potentialSource c 2 φ y := by
        funext y; simp only [F]; ring
      rw [hfun, integral_sub (f := fun y ↦ hessianKernel 0 1 y * a y -
          hessianKernel 0 1 y * commutatorSource c 2 φ y)
        (g := fun y ↦ hessianKernel 0 1 y * potentialSource c 2 φ y) (hi1.sub hi2) hi3,
        integral_sub (f := fun y ↦ hessianKernel 0 1 y * a y)
          (g := fun y ↦ hessianKernel 0 1 y * commutatorSource c 2 φ y) hi1 hi2]
    rw [this]; ring
  have hca : mixedCoefficient a = mixedCoefficient (weightedVorticity c ω) := by
    unfold mixedCoefficient
    congr 1
    refine setIntegral_congr_fun measurableSet_quadrant fun y hy ↦ ?_
    simp only [a]
    rw [localizedVorticity_eq hS hSR hy.2.le]
  rw [hlin, hca]
  -- the two small coefficients
  have hpi := Real.pi_pos
  have hcZ1 : |mixedCoefficient (commutatorSource c 2 φ)| ≤ 18 * K := by
    unfold mixedCoefficient
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
    have hI : |∫ y in quadrant, hessianKernel 0 1 y * commutatorSource c 2 φ y| ≤
        9 * Real.pi / 2 * K := by
      refine abs_setIntegral_le_of_support measurableSet_quadrant
        (measurableSet_ball (x := (0 : ℝ^2)) (ε := 3 * cutoffRadius c 2))
        (g := fun y ↦ K / (2 * cutoffRadius c 2 ^ 2) * ‖y‖ ^ ((2 : ℝ) - 2)) (by positivity)
        ?_ ?_ ?_
      · intro y hy hyT
        rw [hs2 y hy.2 (by simpa using hyT), mul_zero]
      · intro y ⟨hy, _⟩
        rw [show ((2 : ℝ) - 2) = 0 by norm_num, Real.rpow_zero, mul_one, abs_mul]
        by_cases hyR : cutoffRadius c 2 ≤ ‖y‖
        · have hZ := abs_commutatorSource_le hS hβ1 hB hgrad hC₁0 hC₂0 hC₁ hC₂ hy.2.le
          rw [← hK_def] at hZ
          have hKer : |hessianKernel 0 1 y| ≤ 1 / (2 * cutoffRadius c 2 ^ 2) := by
            refine (abs_hessianKernel_le 0 1 y).trans ?_
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          calc |hessianKernel 0 1 y| * |commutatorSource c 2 φ y|
              ≤ 1 / (2 * cutoffRadius c 2 ^ 2) * K :=
                mul_le_mul hKer hZ (abs_nonneg _) (by positivity)
            _ = K / (2 * cutoffRadius c 2 ^ 2) := by ring
        · rw [commutatorSource_eq_zero hc φ (Or.inl (not_le.mp hyR)), abs_zero, mul_zero]
          positivity
      · rw [lintegral_ball_zero_rpow (by positivity) (by positivity) (by norm_num)]
        apply le_of_eq
        congr 1
        rw [Real.rpow_two]
        field_simp
        ring
    calc 4 / Real.pi * |∫ y in quadrant, hessianKernel 0 1 y * commutatorSource c 2 φ y|
        ≤ 4 / Real.pi * (9 * Real.pi / 2 * K) := by gcongr
      _ = 18 * K := by field_simp; ring
  have hcZ2 := abs_mixedCoefficient_potentialSource_le hS hβ1 hB hgrad
  calc |mixedCoefficient (weightedVorticity c ω) - mixedCoefficient (commutatorSource c 2 φ) -
        mixedCoefficient (potentialSource c 2 φ) - mixedCoefficient (weightedVorticity c ω)|
      = |mixedCoefficient (commutatorSource c 2 φ) +
          mixedCoefficient (potentialSource c 2 φ)| := by
        rw [← abs_neg]; ring_nf
    _ ≤ 18 * K + 12 * B * c ^ β := (abs_add_le _ _).trans (add_le_add hcZ1 hcZ2)


/-- **Chen and Hou, Part I, Proposition 6.7, conditional on the gradient bound of
Proposition 6.6.** Let `α > 0` and `0 < β < 1`. There are `ν > 0` and `C ≥ 0` such that the
following holds for every rescaled stream function `φ` of a vorticity `ω` as in Section 6.2
(`IsSupportedRescaledStream c S ω φ`) with `C_l (1 + S) < ν`, every `M` with
`|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper half-plane, and every `B ≥ 0` with
`|∇φ†(x)| ≤ B min(|x|, |x|^{1-β})` on the closed upper half-disc of radius `2R₂` (the conclusion
of Proposition 6.6):

* at every point `x` of the open upper half-plane with `|x| ≤ R₂/2`, the Green potential
  `G[Ω†] = (-Δ)⁻¹Ω†` is `C²` near `x` (it is `φ† χ₂ + G[Z₁,₂] + G[Z₂,₂]` there), and
  `|∇²(φ† χ₂)(x) - ∇²(-Δ)⁻¹Ω†(x)| ≤ C C_l^β (B + M)` entrywise;
* (6.30) `∂_xy φ†(0) = ∂_xy φ(0)` and `|∂_xy φ†(0) - c_{Ω†}| ≤ C C_l^β (B + M)`, where the paper's
  `∂_xy(-Δ)⁻¹Ω†(0)` is read as the coefficient `c_{Ω†} = (4/π) ∫_{ℝ²₊₊} y₀ y₁ |y|⁻⁴ Ω†(y) dy`
  of `x₀ x₁` in `G[Ω†]` (`mixedCoefficient`, equal to `-strainAtOrigin Ω†`), which is defined
  without second derivatives of `G[Ω†]` at the wall.

With Proposition 6.6, `B ≤ C' M`, which gives the printed `≲ C_l^β M`. -/
theorem exists_hessian_bound_of_gradient_bound {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ1 : β < 1) :
    ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧
      ∀ ⦃c S M B : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        (∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M) → 0 ≤ B →
        (∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
          ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) →
        (∀ x : ℝ^2, 0 < x 1 → ‖x‖ ≤ cutoffRadius c 2 / 2 →
          ContDiffAt ℝ 2 (halfSpaceGreenPotential (weightedVorticity c ω)) x ∧
          ∀ i j : Fin 2,
            |(∂[i] (∂[j] (fun y ↦ weightedStream c φ y * localCutoff c 2 y))) x -
              (∂[i] (∂[j] (halfSpaceGreenPotential (weightedVorticity c ω)))) x| ≤
              C * c ^ β * (B + M)) ∧
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 =
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 ∧
        |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 -
            IncompressibleFlow.mixedCoefficient (weightedVorticity c ω)| ≤
          C * c ^ β * (B + M) := by
  -- the constants of the cutoff: its first derivatives are `O(1/R)` and its Laplacian `O(1/R²)`
  obtain ⟨D₀, hD₀0, hD₀⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le (n := 2) 0
  obtain ⟨D₁, hD₁0, hD₁⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le (n := 2) 1
  obtain ⟨C₂, hC₂0, hC₂'⟩ :=
    SobolevSpace.Approximation.exists_abs_laplacian_radialCutoff_le (n := 2)
  set C₁ := D₀ + D₁ with hC₁_def
  have hC₁0 : 0 ≤ C₁ := by positivity
  set A := 18 * (64 * C₁ + 256 * C₂) with hA_def
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(4 ^ 6)⁻¹, A + 67, by positivity, by positivity, ?_⟩
  intro c S M B ω φ hS hν hM hB hgrad
  have hc := hS.scale_pos
  have hR := cutoffRadius_pos hc 2
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hcβ : 0 ≤ c ^ β := (Real.rpow_pos_of_pos hc β).le
  have hcS : c * S < (4 ^ 2)⁻¹ := by
    have h1 : c * S < (4 ^ 6)⁻¹ := by linarith [mul_add c 1 S]
    have h2 : ((4 : ℝ) ^ 6)⁻¹ ≤ (4 ^ 2)⁻¹ := by norm_num
    linarith
  -- the smallness of `C_l S` puts the support of the vorticity inside the disc of `χ₂`
  have hSR : S ≤ cutoffRadius c 2 := (lt_cutoffRadius_of_mul_lt hc hcS).le
  have hC₁ : ∀ (i : Fin 2) (x : ℝ^2),
      |(∂[i] (localCutoff c 2)) x| ≤ C₁ * (cutoffRadius c 2)⁻¹ := by
    intro i x
    have hinv : 0 ≤ (cutoffRadius c 2)⁻¹ := (inv_pos.mpr hR).le
    fin_cases i
    · exact (hD₀ _ hR x).trans (mul_le_mul_of_nonneg_right (by linarith) hinv)
    · exact (hD₁ _ hR x).trans (mul_le_mul_of_nonneg_right (by linarith) hinv)
  have hC₂ : ∀ x : ℝ^2, |laplacian (localCutoff c 2) x| ≤ C₂ * (cutoffRadius c 2)⁻¹ ^ 2 :=
    fun x ↦ hC₂' _ hR x
  have hfinal : ∀ k : ℝ, 0 ≤ k → k ≤ 67 →
      18 * ((64 * C₁ + 256 * C₂) * B * c ^ β) + k * B * c ^ β ≤ (A + 67) * c ^ β * (B + M) := by
    intro k hk0 hk
    have e : 18 * ((64 * C₁ + 256 * C₂) * B * c ^ β) + k * B * c ^ β = (A + k) * (c ^ β * B) := by
      rw [hA_def]; ring
    rw [e]
    have h1 : (A + k) * (c ^ β * B) ≤ (A + 67) * (c ^ β * B) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hcβ hB)
    have h2 : 0 ≤ (A + 67) * (c ^ β * M) := mul_nonneg (by linarith) (mul_nonneg hcβ hM0)
    nlinarith
  refine ⟨fun x hx hxR ↦ ?_, mixedDeriv_weightedStream_zero hS, ?_⟩
  -- the interior Hessian: the difference is `-∇²(G[Z₁,₂] + G[Z₂,₂])`, and both potentials have
  -- second derivatives of size `B C_l^β`
  · obtain ⟨hcd, heq⟩ := hessian_localizedStream_sub_eq hS hSR hx hxR
    refine ⟨hcd, fun i j ↦ ?_⟩
    rw [heq i j, abs_neg]
    have h1 := abs_secondPartialDeriv_greenPotential_commutatorSource_le hS hβ1 hB hgrad hC₁0
      hC₂0 hC₁ hC₂ hx hxR i j
    have h2 := abs_secondPartialDeriv_greenPotential_potentialSource_le hS hβ hβ1 hB hgrad hx
      hxR i j
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (by
      have := hfinal 55 (by norm_num) (by norm_num)
      linarith))
  -- the coefficient at the origin, (6.30)
  · exact (abs_mixedDeriv_weightedStream_sub_le hS hα hβ hβ1 hB hM hgrad hC₁0 hC₂0 hC₁ hC₂
      hSR).trans (hfinal 12 (by norm_num) (by norm_num))

end Main

/-- **Part I, Proposition 6.7.** For `α > 0` and `0 < β < 1` there are `ν < 1/32` and `C` such
that, whenever `C_l (1 + S) < ν` and `|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper
half-plane, at every point `x` of the open upper half-plane with `|x| ≤ R₂/2` the potential
`G[Ω†] = (-Δ)⁻¹ Ω†` is `C²` and

`|∇²(φ† χ₂)(x) - ∇²(-Δ)⁻¹Ω†(x)| ≤ C C_l^β M`,

and (6.30): `∂_xy φ†(0) = ∂_xy φ(0)` and `|∂_xy φ†(0) - c_{Ω†}| ≤ C C_l^β M`, where
`c_{Ω†} = (4/π) ∫_{ℝ²₊₊} y₀ y₁ |y|⁻⁴ Ω†(y) dy` (`IncompressibleFlow.mixedCoefficient`) is the
paper's `∂_xy (-Δ)⁻¹ Ω†(0)`, equal to `-strainAtOrigin Ω†`. The gradient bound it uses is
Proposition 6.6 (`exists_norm_fderiv_weightedStream_le`). -/
theorem exists_hessian_localizedStream_sub_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ1 : β < 1) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        (∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M) →
        (∀ x : ℝ^2, 0 < x 1 → ‖x‖ ≤ cutoffRadius c 2 / 2 →
          ContDiffAt ℝ 2 (halfSpaceGreenPotential (weightedVorticity c ω)) x ∧
          ∀ i j : Fin 2,
            |(∂[i] (∂[j] (fun y ↦ weightedStream c φ y * localCutoff c 2 y))) x -
              (∂[i] (∂[j] (halfSpaceGreenPotential (weightedVorticity c ω)))) x| ≤
              C * c ^ β * M) ∧
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 =
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 ∧
        |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 -
            IncompressibleFlow.mixedCoefficient (weightedVorticity c ω)| ≤ C * c ^ β * M := by
  obtain ⟨ν₁, C₁, hν₁, hν₁32, hC₁, h66⟩ := exists_norm_fderiv_weightedStream_le hα hβ hβ1
  obtain ⟨ν₂, C₂, hν₂, hC₂, hcore⟩ := exists_hessian_bound_of_gradient_bound hα hβ hβ1
  refine ⟨min ν₁ ν₂, C₂ * (C₁ + 1), lt_min hν₁ hν₂, (min_le_left _ _).trans_lt hν₁32,
    by positivity, ?_⟩
  intro c S M ω φ hS hν hM
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hgrad := (h66 hS (hν.trans_le (min_le_left _ _)) hM).1
  have hB : 0 ≤ C₁ * M := by positivity
  obtain ⟨hhess, hmix, hcoef⟩ := hcore hS (hν.trans_le (min_le_right _ _)) hM hB
    (fun x hx hxR ↦ by simpa only [mul_assoc] using hgrad x hx hxR)
  have hsum : C₂ * c ^ β * (C₁ * M + M) = C₂ * (C₁ + 1) * c ^ β * M := by ring
  refine ⟨fun x hx hxR ↦ ⟨(hhess x hx hxR).1, fun i j ↦ ?_⟩, hmix, ?_⟩
  · exact ((hhess x hx hxR).2 i j).trans_eq hsum
  · exact hcoef.trans_eq hsum

end Euler.BoundaryBlowup
