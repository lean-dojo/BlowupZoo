/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankVelocity
public import EulerBlowup.Boundary.Stability.FiniteRankComparison
public import EulerBlowup.Boundary.Stability.FiniteRankVelocityStrain
public import EulerBlowup.Boundary.Velocity.RescaledVelocityComparison
public import EulerBlowup.Boundary.Velocity.RescaledVelocityHolderComparison
public import EulerBlowup.Boundary.Stability.ResidualNearTools
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The velocity of the finite-rank part against its planar velocity

## Motivation

The finite-rank part `Ŵ₂` has two velocities: the 3D velocity of its stream in the cylinder and
the planar velocity of its half-plane stream. How close are they on the region where the
truncated profile lives, and how fast does their difference vanish at the origin? (step 4 of the
Euler outline, the operators of `Ŵ₂` in Part I, Section 6.4.9; questions `bb-steps` and
`bb-euler`)

## The idea

The corrected nonlocal part of the finite-rank comparison transports the profile by the
difference `Δu = u(φ₂) - ∇^⊥ψ₂` of the 3D velocity of the stream `φ₂ = φ - φ₁` of `ω̂₂` and the
planar velocity of its half-plane stream `ψ₂`. On the closed upper half-plane `ω̂₂` is a
supported source of radius `S' = 2 S(t) + 2 L + 1`, in the weighted class and Hölder with uniform
constants, so the comparisons of the 3D and the planar velocities of a weighted source
(`exists_rescaledVelocity_sub_planarStreamVelocity_le_of_mul`,
`exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul`) give `Δu` and its gradient
within `K δ` on the disc `|x| ≤ 2ν + 1`, with `C_l S' ≲ δ`.

Near the origin the difference centred at the difference `s` of the strains has the near bounds
of the profile velocity expansion: the expansion of `exists_finiteRankVelocity_expansion` holds on
`|x| < 1/2`, with gradient increments on `|x| < 1/4`; the comparisons above cover
`1/4 ≤ |x| ≤ 3/2`, and the points of the vertical axis are limits of points of the quadrant.

## Main results

* `SplitHistory.exists_finiteRankVelocityComparison`: the one-point and two-point comparisons of
  `u(φ₂)` and `∇^⊥ψ₂` with the error `K δ` on the quadrant inside `|x| ≤ 2ν + 1`, at the times of
  the bootstrap premise (all profiles with `P.Spec`, all data and budgets with the bundle and
  the vorticity budgets of the modes, all cutoffs and histories; `K` and the threshold are
  chosen before `ν`, `δ`, the history and the time).
* `centredVelocityDifference` (definition) and `IsVelocityExpansion` (a structure): a velocity
  difference centred at a strain, `(u₀ - w₀ - s x₀, u₁ - w₁ + s x₁)`, and its near bounds: the
  orders `5/2` and `3/2` for the two parts, `3/2` and `1/2` for their gradients;
  `IsVelocityExpansion.mono` in the constant.
* `SplitHistory.exists_isVelocityExpansion_finiteRankPart`: the near bounds of `u(φ₂) - ∇^⊥ψ₂`
  centred at `s`, with the constant `K δ`, and `|s| ≤ K δ` (the same scope).

## Relations

The comparisons of the velocities of a weighted source are in
`Velocity/RescaledVelocityComparison.lean` and `Velocity/RescaledVelocityHolderComparison.lean`.
The weighted class and the Hölder constants of `ω̂₂` are
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`) and
`SplitHistory.exists_finiteRankPart_omega_le` (`FiniteRankSpan.lean`); the streams are those of
`SplitHistory.IsSupportedHistory.finiteRankStreams` (`FiniteRankComparison.lean`); the
expansion near the origin is `exists_finiteRankVelocity_expansion` (`FiniteRankVelocity.lean`);
the near bounds are `IsNearBound` (`NearBounds.lean`).

`FiniteRankNonlocalNear.lean` uses the expansion for the near part of the corrected nonlocal
part, `FiniteRankNonlocalFar.lean` uses the comparison for its far part
(`SplitHistory.exists_isVelocityPairComparison_finiteRankPart`), and `FiniteRankEstimate.lean`
uses both for the strain difference `s`.

## What stays open

The vorticity budgets of the modes (`ModeVorticityCertificates`) are a hypothesis, with `P.Spec`
and the bundle. The constants `K` and the thresholds are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.92), Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_add partialDeriv_const_smul partialDeriv_sub)

open PDE (partialDeriv_coord)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-! ### The velocity difference centred at a strain -/

/-- **The velocity difference centred at a strain** `s`: `(u₀ - w₀ - s x₀, u₁ - w₁ + s x₁)`. -/
def centredVelocityDifference (u w : ℝ^2 → ℝ^2) (s : ℝ) (j : Fin 2) (y : ℝ^2) : ℝ :=
  u y j - w y j - s * (if j = 0 then y 0 else -y 1)

/-- The horizontal part of the centred difference. -/
theorem centredVelocityDifference_zero (u w : ℝ^2 → ℝ^2) (s : ℝ) :
    centredVelocityDifference u w s 0 = fun y ↦ u y 0 - w y 0 - s * y 0 := by
  funext y; simp [centredVelocityDifference]

/-- The vertical part of the centred difference. -/
theorem centredVelocityDifference_one (u w : ℝ^2 → ℝ^2) (s : ℝ) :
    centredVelocityDifference u w s 1 = fun y ↦ u y 1 - w y 1 + s * y 1 := by
  funext y; simp [centredVelocityDifference]

/-- The partial derivatives of the centred difference where the components of `u` and `w` are
differentiable: `∂ₖ` of the parts are `∂ₖuⱼ - ∂ₖwⱼ ∓ s δₖⱼ`. -/
theorem partialDeriv_centredVelocityDifference {u w : ℝ^2 → ℝ^2} {s : ℝ} {y : ℝ^2}
    (hu : ∀ j, DifferentiableAt ℝ (fun z ↦ u z j) y)
    (hw : ∀ j, DifferentiableAt ℝ (fun z ↦ w z j) y) (k : Fin 2) :
    (∂[k] (centredVelocityDifference u w s 0)) y =
        (∂[k] fun z ↦ u z 0) y - (∂[k] fun z ↦ w z 0) y - s * (if k = 0 then 1 else 0) ∧
      (∂[k] (centredVelocityDifference u w s 1)) y =
        (∂[k] fun z ↦ u z 1) y - (∂[k] fun z ↦ w z 1) y + s * (if k = 1 then 1 else 0) := by
  have c0 := differentiableAt_apply_coord 0 y
  have c1 := differentiableAt_apply_coord 1 y
  have a : ∀ j : Fin 2, DifferentiableAt ℝ (fun z ↦ u z j - w z j) y := fun j ↦ (hu j).sub (hw j)
  have hd : ∀ i : Fin 2, (∂[k] fun z : ℝ^2 ↦ s * z i) y = s * (∂[k] fun z : ℝ^2 ↦ z i) y :=
    fun i ↦ partialDeriv_const_smul (i := k) (f := fun z : ℝ^2 ↦ z i) (x := y) _
  constructor
  · rw [centredVelocityDifference_zero, partialDeriv_sub (a 0) (c0.const_mul s),
      partialDeriv_sub (hu 0) (hw 0), hd 0, partialDeriv_coord]
  · rw [centredVelocityDifference_one, partialDeriv_add (a 1) (c1.const_mul s),
      partialDeriv_sub (hu 1) (hw 1), hd 1, partialDeriv_coord]

/-- **The near bounds of a velocity difference centred at a strain**: the horizontal part has
order `5/2`, the vertical part `3/2`, their gradients `3/2` and `1/2`, with the constant `A`. -/
structure IsVelocityExpansion (u w : ℝ^2 → ℝ^2) (s A : ℝ) : Prop where
  /-- The horizontal part. -/
  horizontal : IsNearBound (5 / 2) A (centredVelocityDifference u w s 0)
  /-- The vertical part. -/
  vertical : IsNearBound (3 / 2) A (centredVelocityDifference u w s 1)
  /-- The gradient of the horizontal part. -/
  horizontal_deriv : ∀ k : Fin 2,
    IsNearBound (3 / 2) A (∂[k] (centredVelocityDifference u w s 0))
  /-- The gradient of the vertical part. -/
  vertical_deriv : ∀ k : Fin 2,
    IsNearBound (1 / 2) A (∂[k] (centredVelocityDifference u w s 1))

/-- The expansion is monotone in the constant. -/
theorem IsVelocityExpansion.mono {u w : ℝ^2 → ℝ^2} {s A B : ℝ} (h : IsVelocityExpansion u w s A)
    (hAB : A ≤ B) : IsVelocityExpansion u w s B :=
  ⟨h.horizontal.mono hAB, h.vertical.mono hAB, fun k ↦ (h.horizontal_deriv k).mono hAB,
    fun k ↦ (h.vertical_deriv k).mono hAB⟩

/-! ### From the expansion near the origin and the comparisons away from it -/

/-- The unit vector `e₀`. -/
private abbrev e₀ : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- The points `y + t e₀`, `t > 0`, of a point `y` of the closed quadrant with `y₁ > 0` lie in the
quadrant, with norm at most `|y| + t`. -/
private theorem shift_mem {y : ℝ^2} (hy0 : 0 ≤ y 0) (hy1 : 0 < y 1) {t : ℝ} (ht : 0 < t) :
    y + t • e₀ ∈ quadrant ∧ ‖y + t • e₀‖ ≤ ‖y‖ + t := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (y + t • e₀) 0 = y 0 + t := by simp [e₀]
    rw [this]; linarith
  · have : (y + t • e₀) 1 = y 1 := by simp [e₀]
    rw [this]; exact hy1
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, e₀, PiLp.norm_single, norm_one, mul_one]

/-- **Bounds pass from the quadrant to its closure**: a function continuous at `y` that is at most
`B` at the points `y + t e₀`, `0 < t < 1/4`, is at most `B` at `y`. -/
private theorem le_of_shift {F : ℝ^2 → ℝ} {y : ℝ^2} {B : ℝ} (hF : ContinuousAt F y)
    (hB : ∀ t : ℝ, 0 < t → t < 1 / 4 → F (y + t • e₀) ≤ B) : F y ≤ B := by
  have hc : Continuous (fun t : ℝ ↦ y + t • e₀) := by fun_prop
  have hT : Tendsto (fun t : ℝ ↦ y + t • e₀) (𝓝[>] 0) (𝓝 y) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (hF.tendsto.comp hT) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
  exact hB t ht.1 ht.2

/-- The hypotheses of the near bounds of a centred velocity difference: an expansion with the
constant `E` on the upper half disc of radius `1/2` (with the vertical quadratic coefficient `q`),
increments of the gradients on `|x| < 1/4`, `32 |x - z| ≤ |x|`, and the one-point and two-point
comparisons with the error `ε` on the quadrant inside `|x| ≤ 2`. -/
private structure NearVelocityData (u w : ℝ^2 → ℝ^2) (s q E ε : ℝ) : Prop where
  nonneg : 0 ≤ E
  error_nonneg : 0 ≤ ε
  strain : |s| ≤ E
  quadratic : |q| ≤ E
  regular : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 2 → ∀ j,
    ContDiffAt ℝ 1 (fun z ↦ u z j) y ∧ ContDiffAt ℝ 1 (fun z ↦ w z j) y
  grad0 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 / 2 → ∀ k : Fin 2,
    |(∂[k] fun z ↦ u z 0) y - (∂[k] fun z ↦ w z 0) y - (if k = 0 then s else 0)| ≤ E * ‖y‖ ^ 2
  grad1 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 / 2 → ∀ k : Fin 2,
    |(∂[k] fun z ↦ u z 1) y - (∂[k] fun z ↦ w z 1) y - (if k = 0 then 0 else -s + q * y 1)| ≤
      E * ‖y‖ ^ 2
  val0 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 / 2 → |u y 0 - w y 0 - s * y 0| ≤ E * ‖y‖ ^ 3
  val1 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 / 2 →
    |u y 1 - w y 1 + s * y 1 - q / 2 * y 1 ^ 2| ≤ E * ‖y‖ ^ 3
  inc : ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ < 1 / 4 → 32 * ‖x - z‖ ≤ ‖x‖ → ∀ k : Fin 2,
    |((∂[k] fun y ↦ u y 0) x - (∂[k] fun y ↦ w y 0) x) -
        ((∂[k] fun y ↦ u y 0) z - (∂[k] fun y ↦ w y 0) z)| ≤
      E * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
    |((∂[k] fun y ↦ u y 1) x - (∂[k] fun y ↦ w y 1) x - (if k = 0 then 0 else q * x 1)) -
        ((∂[k] fun y ↦ u y 1) z - (∂[k] fun y ↦ w y 1) z - (if k = 0 then 0 else q * z 1))| ≤
      E * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)
  close : ∀ x ∈ quadrant, ‖x‖ ≤ 2 → IsVelocityClose u w ε x
  holder : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 → IsVelocityHolderClose u w ε x z

namespace NearVelocityData

variable {u w : ℝ^2 → ℝ^2} {s q E ε : ℝ}

/-- The components are differentiable, and their gradients continuous, at the points of the open
upper half-plane inside `|y| ≤ 2`. -/
private theorem regular_at (h : NearVelocityData u w s q E ε) {y : ℝ^2} (hy1 : 0 < y 1)
    (hy : ‖y‖ ≤ 2) :
    (∀ j, DifferentiableAt ℝ (fun z ↦ u z j) y) ∧ (∀ j, DifferentiableAt ℝ (fun z ↦ w z j) y) ∧
      ∀ k j : Fin 2, ContinuousAt
        (fun z ↦ (∂[k] fun z ↦ u z j) z - (∂[k] fun z ↦ w z j) z) y := by
  refine ⟨fun j ↦ ((h.regular y hy1 hy j).1).differentiableAt one_ne_zero,
    fun j ↦ ((h.regular y hy1 hy j).2).differentiableAt one_ne_zero, fun k j ↦ ?_⟩
  exact ((h.regular y hy1 hy j).1.partialDeriv (k := 0) k (by norm_num)).continuousAt.sub
    ((h.regular y hy1 hy j).2.partialDeriv (k := 0) k (by norm_num)).continuousAt

/-- The gradient differences on the closed quadrant inside `|y| ≤ 3/2`: at most `ε`. -/
private theorem abs_grad_le (h : NearVelocityData u w s q E ε) {y : ℝ^2} (hy0 : 0 ≤ y 0)
    (hy1 : 0 < y 1) (hy : ‖y‖ ≤ 3 / 2) (k j : Fin 2) :
    |(∂[k] fun z ↦ u z j) y - (∂[k] fun z ↦ w z j) y| ≤ ε := by
  refine le_of_shift (F := fun z ↦ |(∂[k] fun z ↦ u z j) z - (∂[k] fun z ↦ w z j) z|)
    ((h.regular_at hy1 (by linarith)).2.2 k j).abs fun t ht ht4 ↦ ?_
  obtain ⟨hq, hn⟩ := shift_mem hy0 hy1 ht
  exact (h.close _ hq (by linarith)).partialDeriv k j

/-- The values on the closed quadrant inside `|y| ≤ 3/2`: at most `2 (E + ε)`. -/
private theorem abs_val_le (h : NearVelocityData u w s q E ε) {y : ℝ^2} (hy0 : 0 ≤ y 0)
    (hy1 : 0 < y 1) (hy : ‖y‖ ≤ 3 / 2) (j : Fin 2) :
    |centredVelocityDifference u w s j y| ≤ 2 * (E + ε) := by
  have hr := h.regular_at hy1 (by linarith)
  have hc : ContinuousAt (fun z ↦ |centredVelocityDifference u w s j z|) y := by
    refine ContinuousAt.abs ?_
    change ContinuousAt (fun z ↦ u z j - w z j - s * (if j = 0 then z 0 else -z 1)) y
    refine (((hr.1 j).continuousAt).sub ((hr.2.1 j).continuousAt)).sub
      (continuousAt_const.mul ?_)
    split_ifs
    · exact (differentiableAt_apply_coord 0 y).continuousAt
    · exact (differentiableAt_apply_coord 1 y).continuousAt.neg
  refine le_of_shift hc fun t ht ht4 ↦ ?_
  obtain ⟨hq, hn⟩ := shift_mem hy0 hy1 ht
  have hcl := h.close _ hq (by linarith)
  set y' := y + t • e₀
  have h0 : y' 0 ≤ 2 := (le_abs_self _).trans ((abs_apply_le_norm y' 0).trans (by linarith))
  have h1 : y' 1 ≤ 2 := (le_abs_self _).trans ((abs_apply_le_norm y' 1).trans (by linarith))
  have hs := h.strain
  have hε := h.error_nonneg
  fin_cases j
  · have e : centredVelocityDifference u w s 0 y' = (u y' 0 - w y' 0) - s * y' 0 := by
      simp [centredVelocityDifference]
    simp only [Fin.zero_eta]
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hq.1]
    nlinarith [hcl.horizontal, abs_nonneg s, hq.1]
  · have e : centredVelocityDifference u w s 1 y' = (u y' 1 - w y' 1) + s * y' 1 := by
      simp [centredVelocityDifference]
    simp only [Fin.mk_one]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hq.2]
    nlinarith [hcl.vertical, abs_nonneg s, hq.2]

/-- The increments of the gradient differences on the closed quadrant inside `|x|, |z| ≤ 3/2`:
at most `ε |x - z|^{1/2}`. -/
private theorem abs_grad_sub_le (h : NearVelocityData u w s q E ε) {x z : ℝ^2} (hx0 : 0 ≤ x 0)
    (hx1 : 0 < x 1) (hz0 : 0 ≤ z 0) (hz1 : 0 < z 1) (hx : ‖x‖ ≤ 3 / 2) (hz : ‖z‖ ≤ 3 / 2)
    (k j : Fin 2) :
    |((∂[k] fun y ↦ u y j) x - (∂[k] fun y ↦ w y j) x) -
        ((∂[k] fun y ↦ u y j) z - (∂[k] fun y ↦ w y j) z)| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set D : ℝ^2 → ℝ := fun y ↦ (∂[k] fun y ↦ u y j) y - (∂[k] fun y ↦ w y j) y with hD
  have hDx := (h.regular_at hx1 (by linarith)).2.2 k j
  have hDz := (h.regular_at hz1 (by linarith)).2.2 k j
  have hT : ContinuousAt (fun y ↦ D (y + (z - x))) x := by
    have : ContinuousAt (fun y : ℝ^2 ↦ y + (z - x)) x := by fun_prop
    exact ContinuousAt.comp (g := D) (by simpa using hDz) this
  have key : |D x - D (x + (z - x))| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    refine le_of_shift (F := fun y ↦ |D y - D (y + (z - x))|) ((hDx.sub hT).abs)
      fun t ht ht4 ↦ ?_
    obtain ⟨hqx, hnx⟩ := shift_mem hx0 hx1 ht
    obtain ⟨hqz, hnz⟩ := shift_mem hz0 hz1 ht
    have e : x + t • e₀ + (z - x) = z + t • e₀ := by abel
    have e2 : x + t • e₀ - (z + t • e₀) = x - z := by abel
    have hh := (h.holder _ hqx _ hqz (by linarith) (by linarith)).near (by linarith)
      (by linarith) k j
    rw [e2] at hh
    simp only [e]
    exact hh
  rw [show x + (z - x) = z by abel] at key
  exact key

end NearVelocityData

/-! ### Arithmetic of the half-integer powers -/

/-- `r² = r^{3/2} r^{1/2}` and `r = r^{1/2} r^{1/2}` for `r > 0`. -/
private theorem sq_eq_rpow_mul {r : ℝ} (hr : 0 < r) :
    r ^ 2 = r ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) ∧ r = r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
  constructor
  · rw [← Real.rpow_add hr, show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  · rw [← Real.rpow_add hr, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-- `r^{1/2} ≤ 6 h^{1/2}` for `0 ≤ r ≤ 32 h`. -/
private theorem rpow_half_le_of_le_mul {r h : ℝ} (hr : 0 ≤ r) (hrh : r ≤ 32 * h) :
    r ^ (1 / 2 : ℝ) ≤ 6 * h ^ (1 / 2 : ℝ) := by
  have hh : 0 ≤ h := by linarith
  calc r ^ (1 / 2 : ℝ) ≤ (36 * h) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hr (by linarith) (by norm_num)
    _ = 6 * h ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hh, show (36 : ℝ) = 6 ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num

/-- The half-integer powers of `r ≥ 1/4`: `r^{3/2} ≥ 1/8` and `r^{1/2} ≥ 1/2`. -/
private theorem rpow_ge_of_quarter_le {r : ℝ} (hr : 1 / 4 ≤ r) :
    1 / 8 ≤ r ^ (3 / 2 : ℝ) ∧ 1 / 2 ≤ r ^ (1 / 2 : ℝ) := by
  constructor
  · calc (1 / 8 : ℝ) = (1 / 4) ^ (3 / 2 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ r ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hr (by norm_num)
  · calc (1 / 2 : ℝ) = (1 / 4) ^ (1 / 2 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ r ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hr (by norm_num)

/-- `h ≤ h^{1/2} r^{1/2}` for `0 ≤ h ≤ r`, and `r^{3/2} ≤ r^{1/2}` for `0 ≤ r ≤ 1`. -/
private theorem rpow_half_facts {r h : ℝ} (hh : 0 ≤ h) (hhr : h ≤ r) (hr1 : r ≤ 1) :
    h ≤ h ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) ∧ r ^ (3 / 2 : ℝ) ≤ r ^ (1 / 2 : ℝ) := by
  have hr : 0 ≤ r := hh.trans hhr
  constructor
  · calc h = h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add' hh (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
            Real.rpow_one]
      _ ≤ h ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh hhr (by norm_num))
            (Real.rpow_nonneg hh _)
  · exact Real.rpow_le_rpow_of_exponent_ge' hr hr1 (by norm_num) (by norm_num)

/-- `s [k = 0] = s δₖ₀`. -/
private theorem mul_ite_eq (s : ℝ) (k : Fin 2) (j : Fin 2) :
    s * (if k = j then 1 else 0) = if k = j then s else 0 := by
  split_ifs <;> simp

namespace NearVelocityData

variable {u w : ℝ^2 → ℝ^2} {s q E ε : ℝ}

/-- The horizontal part has near bounds of order `5/2`. -/
private theorem horizontal (h : NearVelocityData u w s q E ε) :
    IsNearBound (5 / 2) (64 * (E + ε)) (centredVelocityDifference u w s 0) := by
  have hE := h.nonneg
  have hε := h.error_nonneg
  have hs := h.strain
  have e0 : (if (0 : Fin 2) = 0 then s else 0) = s := by simp
  have e1 : (if (1 : Fin 2) = 0 then s else 0) = 0 := by simp
  have key := IsNearBound.of_fderiv (p := 5 / 2) (A := 16 * (E + ε))
    (f := centredVelocityDifference u w s 0) (by positivity)
    (fun x hx0 hx1 hx ↦ by
      obtain ⟨hu, hw, -⟩ := h.regular_at hx1 (by linarith)
      rw [centredVelocityDifference_zero]
      exact ((hu 0).sub (hw 0)).sub ((differentiableAt_apply_coord 0 x).const_mul s))
    (fun x hx0 hx1 hx ↦ by
      rw [show (5 / 2 : ℝ) + 1 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hr := IsNearBound.norm_pos_of_pos hx1
      have hEx : E * ‖x‖ ^ 3 ≤ 16 * (E + ε) * ‖x‖ ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      by_cases hx2 : ‖x‖ < 1 / 2
      · have h0 := h.val0 x hx1 hx2
        rw [centredVelocityDifference_zero]
        linarith
      · push Not at hx2
        have h0 := h.abs_val_le hx0 hx1 hx 0
        have h8 : 1 / 8 ≤ ‖x‖ ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hx2 3; norm_num at this; linarith
        have := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 16 * (E + ε))
        linarith)
    (fun x hx0 hx1 hx ↦ by
      rw [show (5 / 2 : ℝ) - 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      obtain ⟨hu, hw, -⟩ := h.regular_at hx1 (by linarith)
      refine (norm_fderiv_le_abs_add_abs _ x).trans ?_
      rw [(partialDeriv_centredVelocityDifference hu hw 0).1,
        (partialDeriv_centredVelocityDifference hu hw 1).1, mul_ite_eq, mul_ite_eq, e0, e1]
      have hEx : E * ‖x‖ ^ 2 ≤ (E + ε) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hEx' : 0 ≤ (E + ε) * ‖x‖ ^ 2 := by positivity
      by_cases hx2 : ‖x‖ < 1 / 2
      · have g0 := h.grad0 x hx1 hx2 0
        have g1 := h.grad0 x hx1 hx2 1
        rw [e0] at g0; rw [e1] at g1
        linarith
      · push Not at hx2
        have d0 := h.abs_grad_le hx0 hx1 hx 0 0
        have d1 := h.abs_grad_le hx0 hx1 hx 1 0
        have h4 : 1 / 4 ≤ ‖x‖ ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ E + ε)
        have a0 := abs_sub ((∂[0] fun z ↦ u z 0) x - (∂[0] fun z ↦ w z 0) x) s
        rw [sub_zero]
        linarith)
  refine key.mono (le_of_eq ?_)
  rw [show (5 / 2 : ℝ) - 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, abs_of_nonneg (by norm_num),
    Real.rpow_natCast]
  ring

/-- The vertical part has near bounds of order `3/2`. -/
private theorem vertical (h : NearVelocityData u w s q E ε) :
    IsNearBound (3 / 2) (16 * (E + ε)) (centredVelocityDifference u w s 1) := by
  have hE := h.nonneg
  have hε := h.error_nonneg
  have hs := h.strain
  have hq := h.quadratic
  have e0 : (if (0 : Fin 2) = 1 then s else 0) = 0 := by simp
  have e1 : (if (1 : Fin 2) = 1 then s else 0) = s := by simp
  have key := IsNearBound.of_fderiv (p := 3 / 2) (A := 8 * (E + ε))
    (f := centredVelocityDifference u w s 1) (by positivity)
    (fun x hx0 hx1 hx ↦ by
      obtain ⟨hu, hw, -⟩ := h.regular_at hx1 (by linarith)
      rw [centredVelocityDifference_one]
      exact ((hu 1).sub (hw 1)).add ((differentiableAt_apply_coord 1 x).const_mul s))
    (fun x hx0 hx1 hx ↦ by
      rw [show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hr := IsNearBound.norm_pos_of_pos hx1
      by_cases hx2 : ‖x‖ < 1 / 2
      · have h0 := h.val1 x hx1 hx2
        rw [centredVelocityDifference_one]
        have hx1r : x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
          have := abs_apply_le_norm x 1
          nlinarith [abs_nonneg (x 1), sq_abs (x 1)]
        have hq2 : |q / 2 * x 1 ^ 2| ≤ E / 2 * ‖x‖ ^ 2 := by
          rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg (x 1))]
          have := mul_le_mul hq hx1r (sq_nonneg _) hE
          linarith
        have h3 : E * ‖x‖ ^ 3 ≤ E * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x‖]) hE
        have hEx : E * ‖x‖ ^ 2 ≤ (E + ε) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have ht := abs_sub_abs_le_abs_sub (u x 1 - w x 1 + s * x 1) (q / 2 * x 1 ^ 2)
        have hEx' : 0 ≤ (E + ε) * ‖x‖ ^ 2 := by positivity
        have := abs_add_le (u x 1 - w x 1 + s * x 1 - q / 2 * x 1 ^ 2) (q / 2 * x 1 ^ 2)
        simp only [sub_add_cancel] at this
        linarith
      · push Not at hx2
        have h0 := h.abs_val_le hx0 hx1 hx 1
        have h4 : 1 / 4 ≤ ‖x‖ ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 8 * (E + ε))
        linarith)
    (fun x hx0 hx1 hx ↦ by
      rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one]
      obtain ⟨hu, hw, -⟩ := h.regular_at hx1 (by linarith)
      refine (norm_fderiv_le_abs_add_abs _ x).trans ?_
      rw [(partialDeriv_centredVelocityDifference hu hw 0).2,
        (partialDeriv_centredVelocityDifference hu hw 1).2, mul_ite_eq, mul_ite_eq, e0, e1]
      have hr := IsNearBound.norm_pos_of_pos hx1
      by_cases hx2 : ‖x‖ < 1 / 2
      · have g0 := h.grad1 x hx1 hx2 0
        have g1 := h.grad1 x hx1 hx2 1
        have i0 : (if (0 : Fin 2) = 0 then (0 : ℝ) else -s + q * x 1) = 0 := by simp
        have i1 : (if (1 : Fin 2) = 0 then (0 : ℝ) else -s + q * x 1) = -s + q * x 1 := by simp
        rw [i0] at g0; rw [i1] at g1
        have hx1r : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
        have hqx : |q * x 1| ≤ E * ‖x‖ := by
          rw [abs_mul]; exact mul_le_mul hq hx1r (abs_nonneg _) hE
        have h2 : E * ‖x‖ ^ 2 ≤ E * ‖x‖ := mul_le_mul_of_nonneg_left (by nlinarith) hE
        have hEx : E * ‖x‖ ≤ (E + ε) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) hr.le
        have a1 := abs_add_le ((∂[1] fun z ↦ u z 1) x - (∂[1] fun z ↦ w z 1) x - (-s + q * x 1))
          (q * x 1)
        have e : (∂[1] fun z ↦ u z 1) x - (∂[1] fun z ↦ w z 1) x - (-s + q * x 1) + q * x 1 =
            (∂[1] fun z ↦ u z 1) x - (∂[1] fun z ↦ w z 1) x + s := by ring
        rw [e] at a1
        simp only [add_zero, sub_zero] at g0 ⊢
        have : 0 ≤ (E + ε) * ‖x‖ := by positivity
        linarith
      · push Not at hx2
        have d0 := h.abs_grad_le hx0 hx1 hx 0 1
        have d1 := h.abs_grad_le hx0 hx1 hx 1 1
        have := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ 8 * (E + ε))
        have a1 := abs_add_le ((∂[1] fun z ↦ u z 1) x - (∂[1] fun z ↦ w z 1) x) s
        simp only [add_zero]
        linarith)
  refine key.mono (le_of_eq ?_)
  rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, abs_one, Real.rpow_one]
  ring

end NearVelocityData

namespace NearVelocityData

variable {u w : ℝ^2 → ℝ^2} {s q E ε : ℝ}

/-- The pairs of the near bounds: `|z| ≤ 3/2 |x|`, `z₀ ≥ 0`, `z₁ > 0`. -/
private theorem pair_facts {x z : ℝ^2} (hxz : ‖x - z‖ ≤ ‖x‖ / 2) :
    ‖z‖ ≤ 3 / 2 * ‖x‖ := by
  have := norm_sub_norm_le z x
  rw [norm_sub_rev] at this
  linarith [norm_sub_rev x z]

/-- The gradient of the horizontal part has near bounds of order `3/2`. -/
private theorem horizontal_deriv (h : NearVelocityData u w s q E ε) (k : Fin 2) :
    IsNearBound (3 / 2) (20 * (E + ε)) (∂[k] (centredVelocityDifference u w s 0)) := by
  have hE := h.nonneg
  have hε := h.error_nonneg
  have hs := h.strain
  -- the formula of the gradient
  have hD : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 2 →
      (∂[k] (centredVelocityDifference u w s 0)) y =
        (∂[k] fun z ↦ u z 0) y - (∂[k] fun z ↦ w z 0) y - (if k = 0 then s else 0) :=
    fun y hy1 hy ↦ by
      obtain ⟨hu, hw, -⟩ := h.regular_at hy1 hy
      rw [(partialDeriv_centredVelocityDifference hu hw k).1, mul_ite_eq]
  have hval : ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |(∂[k] (centredVelocityDifference u w s 0)) y| ≤ 4 * (E + ε) * ‖y‖ ^ 2 ∧
        (‖y‖ < 1 / 2 → |(∂[k] (centredVelocityDifference u w s 0)) y| ≤ E * ‖y‖ ^ 2) := by
    intro y hy0 hy1 hy
    rw [hD y hy1 (by linarith)]
    have hnear : ‖y‖ < 1 / 2 →
        |(∂[k] fun z ↦ u z 0) y - (∂[k] fun z ↦ w z 0) y - (if k = 0 then s else 0)| ≤
          E * ‖y‖ ^ 2 := fun hy2 ↦ h.grad0 y hy1 hy2 k
    refine ⟨?_, hnear⟩
    by_cases hy2 : ‖y‖ < 1 / 2
    · have := hnear hy2
      have : E * ‖y‖ ^ 2 ≤ 4 * (E + ε) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    · push Not at hy2
      have d := h.abs_grad_le hy0 hy1 hy k 0
      have h4 : 1 / 4 ≤ ‖y‖ ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * (E + ε))
      have hite : |(if k = 0 then s else 0)| ≤ E := by split_ifs <;> simp [hs, hE]
      have := abs_sub ((∂[k] fun z ↦ u z 0) y - (∂[k] fun z ↦ w z 0) y) (if k = 0 then s else 0)
      linarith
  refine ⟨fun x hx0 hx1 hx ↦ ?_, fun x z hx0 hx1 hz0 hz1 hx hxz ↦ ?_⟩
  · rw [show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have := (hval x hx0 hx1 hx).1
    have : 4 * (E + ε) * ‖x‖ ^ 2 ≤ 20 * (E + ε) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · have hr := IsNearBound.norm_pos_of_pos hx1
    have hz := pair_facts hxz
    have hzr : 0 < ‖z‖ := IsNearBound.norm_pos_of_pos hz1
    have hh : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hp : 0 ≤ ‖x‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hr.le _
    rw [hD x hx1 (by linarith), hD z hz1 (by linarith)]
    have ediff : (∂[k] fun z ↦ u z 0) x - (∂[k] fun z ↦ w z 0) x - (if k = 0 then s else 0) -
        ((∂[k] fun z ↦ u z 0) z - (∂[k] fun z ↦ w z 0) z - (if k = 0 then s else 0)) =
        ((∂[k] fun y ↦ u y 0) x - (∂[k] fun y ↦ w y 0) x) -
          ((∂[k] fun y ↦ u y 0) z - (∂[k] fun y ↦ w y 0) z) := by ring
    rw [ediff]
    have hEε : 0 ≤ (E + ε) * (‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by positivity
    by_cases hx4 : ‖x‖ < 1 / 4
    · by_cases hc : 32 * ‖x - z‖ ≤ ‖x‖
      · have := (h.inc x z hx1 hz1 hx4 hc k).1
        have : E * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) ≤
            20 * (E + ε) * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp) hh
        linarith
      · push Not at hc
        have vx := (hval x hx0 hx1 (by linarith)).2 (by linarith)
        have vz := (hval z hz0 hz1 (by linarith)).2 (by linarith)
        rw [hD x hx1 (by linarith)] at vx
        rw [hD z hz1 (by linarith)] at vz
        have hzx : ‖z‖ ^ 2 ≤ 9 / 4 * ‖x‖ ^ 2 := by nlinarith
        have hsq := (sq_eq_rpow_mul hr).1
        have h6 := rpow_half_le_of_le_mul hr.le hc.le
        have hb : ‖x‖ ^ 2 ≤ 6 * (‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
          rw [hsq]; nlinarith
        have := abs_sub ((∂[k] fun y ↦ u y 0) x - (∂[k] fun y ↦ w y 0) x - (if k = 0 then s else 0))
          ((∂[k] fun y ↦ u y 0) z - (∂[k] fun y ↦ w y 0) z - (if k = 0 then s else 0))
        have ediff' : (∂[k] fun y ↦ u y 0) x - (∂[k] fun y ↦ w y 0) x - (if k = 0 then s else 0) -
            ((∂[k] fun y ↦ u y 0) z - (∂[k] fun y ↦ w y 0) z - (if k = 0 then s else 0)) =
            ((∂[k] fun y ↦ u y 0) x - (∂[k] fun y ↦ w y 0) x) -
              ((∂[k] fun y ↦ u y 0) z - (∂[k] fun y ↦ w y 0) z) := by ring
        rw [ediff'] at this
        have hE1 : E * ‖x‖ ^ 2 ≤ E * (6 * (‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb hE
        have hE2 : E * ‖z‖ ^ 2 ≤ E * (9 / 4 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hzx hE
        have hεP : 0 ≤ ε * (‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
          mul_nonneg hε (mul_nonneg hp hh)
        linarith
    · push Not at hx4
      have hg := h.abs_grad_sub_le hx0 hx1 hz0 hz1 (by linarith) (by linarith) k 0
      have h8 := (rpow_ge_of_quarter_le hx4).1
      have h8' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith : (1 : ℝ) ≤ 8 * ‖x‖ ^ (3 / 2 : ℝ)) hh) hε
      have hEP : 0 ≤ E * (‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
        mul_nonneg hE (mul_nonneg hp hh)
      linarith

/-- The gradient of the vertical part has near bounds of order `1/2`. -/
private theorem vertical_deriv (h : NearVelocityData u w s q E ε) (k : Fin 2) :
    IsNearBound (1 / 2) (30 * (E + ε)) (∂[k] (centredVelocityDifference u w s 1)) := by
  have hE := h.nonneg
  have hε := h.error_nonneg
  have hs := h.strain
  have hq := h.quadratic
  have hD : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 2 →
      (∂[k] (centredVelocityDifference u w s 1)) y =
        (∂[k] fun z ↦ u z 1) y - (∂[k] fun z ↦ w z 1) y + (if k = 1 then s else 0) :=
    fun y hy1 hy ↦ by
      obtain ⟨hu, hw, -⟩ := h.regular_at hy1 hy
      rw [(partialDeriv_centredVelocityDifference hu hw k).2, mul_ite_eq]
  -- the linear part `q x₁ δₖ₁`
  have hlin : ∀ y : ℝ^2, |(if k = 0 then 0 else q * y 1)| ≤ E * ‖y‖ := fun y ↦ by
    split_ifs
    · simp only [abs_zero]; exact mul_nonneg hE (norm_nonneg _)
    · rw [abs_mul]; exact mul_le_mul hq (abs_apply_le_norm y 1) (abs_nonneg _) hE
  have hshift : ∀ y : ℝ^2,
      (∂[k] fun z ↦ u z 1) y - (∂[k] fun z ↦ w z 1) y + (if k = 1 then s else 0) =
        ((∂[k] fun z ↦ u z 1) y - (∂[k] fun z ↦ w z 1) y - (if k = 0 then 0 else -s + q * y 1)) +
          (if k = 0 then 0 else q * y 1) := fun y ↦ by
    fin_cases k
    · simp
    · simp; ring
  have hval : ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |(∂[k] (centredVelocityDifference u w s 1)) y| ≤ 2 * (E + ε) * ‖y‖ ∧
        (‖y‖ < 1 / 2 → |(∂[k] (centredVelocityDifference u w s 1)) y| ≤ 2 * E * ‖y‖) := by
    intro y hy0 hy1 hy
    have hr := IsNearBound.norm_pos_of_pos hy1
    rw [hD y hy1 (by linarith)]
    have hnear : ‖y‖ < 1 / 2 →
        |(∂[k] fun z ↦ u z 1) y - (∂[k] fun z ↦ w z 1) y + (if k = 1 then s else 0)| ≤
          2 * E * ‖y‖ := fun hy2 ↦ by
      rw [hshift y]
      have g := h.grad1 y hy1 hy2 k
      have hl := hlin y
      have h2 : E * ‖y‖ ^ 2 ≤ E * ‖y‖ := mul_le_mul_of_nonneg_left (by nlinarith) hE
      have := abs_add_le ((∂[k] fun z ↦ u z 1) y - (∂[k] fun z ↦ w z 1) y -
        (if k = 0 then 0 else -s + q * y 1)) (if k = 0 then 0 else q * y 1)
      linarith
    refine ⟨?_, hnear⟩
    by_cases hy2 : ‖y‖ < 1 / 2
    · have := hnear hy2
      have : 2 * E * ‖y‖ ≤ 2 * (E + ε) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hr.le
      linarith
    · push Not at hy2
      have d := h.abs_grad_le hy0 hy1 hy k 1
      have := mul_le_mul_of_nonneg_left hy2 (by positivity : (0 : ℝ) ≤ 2 * (E + ε))
      have hite : |(if k = 1 then s else 0)| ≤ E := by split_ifs <;> simp [hs, hE]
      have := abs_add_le ((∂[k] fun z ↦ u z 1) y - (∂[k] fun z ↦ w z 1) y) (if k = 1 then s else 0)
      linarith
  refine ⟨fun x hx0 hx1 hx ↦ ?_, fun x z hx0 hx1 hz0 hz1 hx hxz ↦ ?_⟩
  · rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hr := IsNearBound.norm_pos_of_pos hx1
    have := (hval x hx0 hx1 hx).1
    have : 2 * (E + ε) * ‖x‖ ≤ 30 * (E + ε) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hr.le
    linarith
  · have hr := IsNearBound.norm_pos_of_pos hx1
    have hz := pair_facts hxz
    have hh : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hp : 0 ≤ ‖x‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hr.le _
    have hEε : 0 ≤ (E + ε) * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by positivity
    by_cases hx4 : ‖x‖ < 1 / 4
    · by_cases hc : 32 * ‖x - z‖ ≤ ‖x‖
      · rw [hD x hx1 (by linarith), hD z hz1 (by linarith), hshift x, hshift z]
        have hi := (h.inc x z hx1 hz1 hx4 hc k).2
        have hlx : |(if k = 0 then 0 else q * x 1) - (if k = 0 then 0 else q * z 1)| ≤
            E * ‖x - z‖ := by
          split_ifs
          · simp only [sub_self, abs_zero]; exact mul_nonneg hE (norm_nonneg _)
          · rw [← mul_sub, abs_mul]
            refine mul_le_mul hq ?_ (abs_nonneg _) hE
            have : (x - z) 1 = x 1 - z 1 := by simp
            rw [← this]; exact abs_apply_le_norm (x - z) 1
        obtain ⟨hf1, hf2⟩ := rpow_half_facts (r := ‖x‖) (norm_nonneg (x - z)) (by linarith)
          (by linarith)
        have hb1 : E * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) ≤
            E * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hf2 hh) hE
        have hb2 : E * ‖x - z‖ ≤ E * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (hf1.trans (le_of_eq (mul_comm _ _))) hE
        have e : ((∂[k] fun z ↦ u z 1) x - (∂[k] fun z ↦ w z 1) x -
              (if k = 0 then 0 else -s + q * x 1) + (if k = 0 then 0 else q * x 1)) -
            ((∂[k] fun y ↦ u y 1) z - (∂[k] fun y ↦ w y 1) z -
              (if k = 0 then 0 else -s + q * z 1) + (if k = 0 then 0 else q * z 1)) =
            (((∂[k] fun y ↦ u y 1) x - (∂[k] fun y ↦ w y 1) x - (if k = 0 then 0 else q * x 1)) -
              ((∂[k] fun y ↦ u y 1) z - (∂[k] fun y ↦ w y 1) z -
                (if k = 0 then 0 else q * z 1))) +
            ((if k = 0 then 0 else q * x 1) - (if k = 0 then 0 else q * z 1)) +
            ((if k = 0 then 0 else q * x 1) - (if k = 0 then 0 else q * z 1)) -
            ((if k = 0 then 0 else -s + q * x 1) - (if k = 0 then 0 else -s + q * z 1)) := by ring
        have e2 : (if k = 0 then (0 : ℝ) else -s + q * x 1) -
            (if k = 0 then 0 else -s + q * z 1) =
            (if k = 0 then 0 else q * x 1) - (if k = 0 then 0 else q * z 1) := by
          split_ifs <;> ring
        rw [e, e2, add_sub_cancel_right]
        have := abs_add_le (((∂[k] fun y ↦ u y 1) x - (∂[k] fun y ↦ w y 1) x -
            (if k = 0 then 0 else q * x 1)) - ((∂[k] fun y ↦ u y 1) z -
              (∂[k] fun y ↦ w y 1) z - (if k = 0 then 0 else q * z 1)))
          ((if k = 0 then 0 else q * x 1) - (if k = 0 then 0 else q * z 1))
        have hEP : 0 ≤ E * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
          mul_nonneg hE (mul_nonneg hp hh)
        have hεP : 0 ≤ ε * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
          mul_nonneg hε (mul_nonneg hp hh)
        linarith
      · push Not at hc
        have vx := (hval x hx0 hx1 (by linarith)).2 (by linarith)
        have vz := (hval z hz0 hz1 (by linarith)).2 (by linarith)
        have hzx : ‖z‖ ≤ 3 / 2 * ‖x‖ := hz
        have hsq := (sq_eq_rpow_mul hr).2
        have h6 := rpow_half_le_of_le_mul hr.le hc.le
        have hb : ‖x‖ ≤ 6 * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
          conv_lhs => rw [hsq]
          nlinarith
        have := abs_sub ((∂[k] (centredVelocityDifference u w s 1)) x)
          ((∂[k] (centredVelocityDifference u w s 1)) z)
        have hE1 : E * ‖x‖ ≤ E * (6 * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb hE
        have hE2 : E * ‖z‖ ≤ E * (3 / 2 * ‖x‖) := mul_le_mul_of_nonneg_left hzx hE
        nlinarith
    · push Not at hx4
      rw [hD x hx1 (by linarith), hD z hz1 (by linarith)]
      have hg := h.abs_grad_sub_le hx0 hx1 hz0 hz1 (by linarith) (by linarith) k 1
      have h2 := (rpow_ge_of_quarter_le hx4).2
      have e : (∂[k] fun z ↦ u z 1) x - (∂[k] fun z ↦ w z 1) x + (if k = 1 then s else 0) -
          ((∂[k] fun z ↦ u z 1) z - (∂[k] fun z ↦ w z 1) z + (if k = 1 then s else 0)) =
          ((∂[k] fun y ↦ u y 1) x - (∂[k] fun y ↦ w y 1) x) -
            ((∂[k] fun y ↦ u y 1) z - (∂[k] fun y ↦ w y 1) z) := by ring
      rw [e]
      have h2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith : (1 : ℝ) ≤ 2 * ‖x‖ ^ (1 / 2 : ℝ)) hh) hε
      have hEP : 0 ≤ E * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
        mul_nonneg hE (mul_nonneg hp hh)
      linarith

end NearVelocityData

/-- **The near bounds of a centred velocity difference from its expansion and comparisons**:
the data of `NearVelocityData` with the constants `E` and `ε` give the near bounds of
`IsVelocityExpansion` with the constant `64 (E + ε)`. -/
private theorem NearVelocityData.isVelocityExpansion {u w : ℝ^2 → ℝ^2} {s q E ε : ℝ}
    (h : NearVelocityData u w s q E ε) : IsVelocityExpansion u w s (64 * (E + ε)) := by
  have hE := h.nonneg
  have hε := h.error_nonneg
  exact ⟨h.horizontal, h.vertical.mono (by linarith), fun k ↦ (h.horizontal_deriv k).mono
    (by linarith), fun k ↦ (h.vertical_deriv k).mono (by linarith)⟩

/-- **The velocity of the finite-rank part against its planar velocity**, Part I,
Section 6.4.9: from `P.Spec`, the certificate bundle and the vorticity budgets of the modes there
are `K` and `ν₁` such that at every time of the bootstrap premise with `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, the
3D velocity of `φ₂ = φ - φ₁` and the planar velocity of the mode stream `ψ₂` are `K δ`-close at
the points and the pairs of the quadrant in `|x| ≤ 2ν + 1` (`IsVelocityClose`,
`IsVelocityHolderClose`). The far part of the corrected nonlocal part needs this closeness.
Proof: on the closed upper half-plane `ω̂₂` is a supported source of radius
`S' = 2 S(t) + 2 L + 1` in the weighted class, with a Hölder bound uniform in the history and
the time; the comparisons of the velocities of such a source give the error `C_l S' ≲ δ`. -/
theorem SplitHistory.exists_finiteRankVelocityComparison (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        (∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 →
          IsVelocityClose
            (rescaledVelocity (S.scale t) fun y ↦ S.stream t y - S.remainderStream t y)
            (planarStreamVelocity (S.modeStream t)) (K * δ) x) ∧
        ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 → ‖z‖ ≤ 2 * ν + 1 →
          IsVelocityHolderClose
            (rescaledVelocity (S.scale t) fun y ↦ S.stream t y - S.remainderStream t y)
            (planarStreamVelocity (S.modeStream t)) (K * δ) x z := by
  obtain ⟨νp, Cp, hνp, hCp, hpt⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_le_of_mul
  obtain ⟨νh, Ch, hνh, hCh, hH⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul
  obtain ⟨_, L₂, -, hL₂, hU⟩ := SplitHistory.exists_finiteRankPart_omega_le C
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set νm := min (min νp νh) (1 / 2048) with hνm
  have hνm0 : 0 < νm := lt_min (lt_min hνp hνh) (by norm_num)
  obtain ⟨CV, ν₁, hν₁, hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := max 1 (2 * (1 + L) / νm)) (le_max_left _ _)
  have hν₁1 : 1 ≤ ν₁ := (le_max_left _ _).trans hν₁
  set MV := max CV 0 with hMV
  have hMV0 : 0 ≤ MV := le_max_right _ _
  set A := 2 * (1 + L) with hA
  have hA0 : 0 < A := by positivity
  set K := 2 * Cp * MV * A + 2 * Ch * (MV + L₂ * MV) * A with hK
  refine ⟨K, ν₁, by positivity, hν₁1, fun ν hν δ hδ S t ht ↦ ?_⟩
  have hν1 : 1 ≤ ν := hν₁1.trans hν
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδm : A * δ ≤ νm := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans hν₁))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨hEt, hV₁, hV₂⟩ := ht.finiteRankPart_omega_le C hFV hν hδ
  obtain ⟨-, -, -, hcS', -, -, -⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht.mem hEt
  obtain ⟨hIS₂, h₂⟩ := hS.isSupportedRescaledStream_finiteRankPart hP C hν0 ht.mem hEt
  set c := S.scale t with hcdef
  have hc : 0 < c := hIS₂.scale_pos
  set S' := 2 * S.support t + 2 * L + 1 with hS'def
  have hS'1 : 1 ≤ S' := hIS₂.one_le
  set f := fun y ↦ PDE.Analysis.evenReflection (S.perturbation P χ ν t).omega y -
    PDE.Analysis.evenReflection (S.remainder t).omega y with hfdef
  -- the weighted class and the Hölder bound of `f`
  have hlinMV : ∀ y : ℝ^2, 0 < y 1 → |(S.finiteRankPart P D χ ν t).omega y| ≤ MV * ‖y‖ :=
    fun y hy ↦ (hV₂ y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨-, hU2⟩ := hU χ ν ν₂ δ S hS t ht.mem MV hlinMV
  have hfX : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤
      ENNReal.ofReal MV := by
    rw [← sourceNorm_congr (f := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) *
      (S.finiteRankPart P D χ ν t).omega x) fun y hy ↦ by simp only [hfdef, h₂ y hy.2.le]]
    exact hV₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfL : ∀ y : ℝ^2, 0 < y 1 → |f y| ≤ MV * ‖y‖ := fun y hy ↦ by
    simp only [hfdef]; rw [h₂ y hy.le]; exact hlinMV y hy
  have hfH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |f y - f z| ≤ L₂ * MV * ‖y - z‖ ^ (1 / 2 : ℝ) := fun y z hy hz ↦ by
    simp only [hfdef]; rw [h₂ y hy, h₂ z hz]; exact hU2 y z hy hz
  -- the mode stream
  have hW₂ : S.perturbation P χ ν t - S.remainder t = S.finiteRankPart P D χ ν t := by
    rw [hS.split.eq_sub t ht.mem, sub_sub_cancel]
  have hψF : IsHalfPlaneStream (S.finiteRankPart P D χ ν t).omega (S.modeStream t) := by
    have := hS.split.modeStream t ht.mem
    rw [hW₂] at this
    exact this
  have hψf : IsHalfPlaneStream f (S.modeStream t) :=
    hψF.congr_vorticity fun x hx ↦ h₂ x (le_of_lt hx)
  -- the scale against the radii
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hRS : 2 * ν + 1 ≤ S' := by rw [hS'def]; linarith
  have hcS'' : c * S' ≤ A * δ := by
    have : c * S' ≤ c * (1 + S') := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hcSp : c * (1 + S') < νp :=
    (hcS'.trans_le hδm).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcSh : c * (1 + S') < νh :=
    (hcS'.trans_le hδm).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hcS512 : c * S' ≤ 1 / 512 := by
    have := hδm.trans (min_le_right _ _)
    linarith
  refine ⟨fun x hx hxR ↦ ?_, fun x hx z hz hxR hzR ↦ ?_⟩
  · -- the one-point comparison
    have hxc : ‖x‖ < cutoffRadius c 4 := by
      rw [cutoffRadius, show (4 : ℝ) ^ 4 * c = 256 * c by norm_num, inv_eq_one_div,
        lt_div_iff₀ (by positivity)]
      nlinarith
    obtain ⟨h0, h1, hd⟩ := hpt hIS₂ hcSp hMV0 hfX hfL hψf x hx.1 hx.2 hxc
    have hpow : (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
    have he : Cp * MV * (c * S' + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ≤ K * δ := by
      have h1 : c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ c * S' :=
        calc c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ c * ‖x‖ * 1 :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hc.le (norm_nonneg x))
          _ ≤ c * S' := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hxR.trans hRS) hc.le
      have h2 : Cp * MV * (c * S' + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ≤
          Cp * MV * (2 * (A * δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : 0 ≤ 2 * Ch * (MV + L₂ * MV) * A * δ := by positivity
      rw [hK]; nlinarith
    exact ⟨h0.trans (mul_le_mul_of_nonneg_right he hx.1.le),
      h1.trans (mul_le_mul_of_nonneg_right he hx.2.le), fun j k ↦ (hd j k).trans he⟩
  · -- the two-point comparison
    have hF := hH hIS₂ hcSh hfX hfL hfH hψf hS'1 hcS512 x z hx.2 hz.2 (hxR.trans hRS)
      (hzR.trans hRS)
    have he : Ch * (MV + L₂ * MV) * (c * S' + c * S') ≤ K * δ := by
      have h2 : Ch * (MV + L₂ * MV) * (c * S' + c * S') ≤ Ch * (MV + L₂ * MV) * (2 * (A * δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : 0 ≤ 2 * Cp * MV * A * δ := by positivity
      rw [hK]; nlinarith
    have hq : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
    exact ⟨fun hx1 hz1 j k ↦ ((hF j k).2 hx1 hz1).trans (mul_le_mul_of_nonneg_right he hq),
      fun _ _ j k ↦ (hF j k).1.trans (mul_le_mul_of_nonneg_right he hq)⟩


/-- **The near bounds of the velocity of the finite-rank part against its planar velocity**,
Part I, Section 6.4.9: from `P.Spec`, the certificate bundle and the vorticity budgets of the
modes there are `K` and `ν₁` such that at every time of the bootstrap premise with `ν ≥ ν₁`,
`δ ≤ ν₁⁻¹`, the difference `u(φ₂) - ∇^⊥ψ₂` centred at the difference of the strains
`s = u_x(φ₂)(0) - c_ω(ψ₂)` has the near bounds of `IsVelocityExpansion` with the constant `K δ`,
and `|s| ≤ K δ`: the expansion near the origin (`exists_finiteRankVelocity_expansion`) glued with
the comparisons on `|x| ≤ 2` (`SplitHistory.exists_finiteRankVelocityComparison`). The near part
of the corrected nonlocal part needs these orders of vanishing at the origin. -/
theorem SplitHistory.exists_isVelocityExpansion_finiteRankPart (hP : P.Spec)
    (C : Certificates P D B) {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b)
    {χ : ℝ → ℝ} {ν₂ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        |rescaledStrain (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) -
            streamStrain (S.modeStream t)| ≤ K * δ ∧
        IsVelocityExpansion
          (rescaledVelocity (S.scale t) fun y ↦ S.stream t y - S.remainderStream t y)
          (planarStreamVelocity (S.modeStream t))
          (rescaledStrain (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) -
            streamStrain (S.modeStream t)) (K * δ) := by
  obtain ⟨Kv, νe, hKv, hνe, hexp⟩ :=
    exists_finiteRankVelocity_expansion hP C hV (χ := χ) (ν₂ := ν₂)
  obtain ⟨Kc, νc, hKc, hνc, hcmp⟩ :=
    SplitHistory.exists_finiteRankVelocityComparison (χ := χ) (ν₂ := ν₂) hP C hV
  refine ⟨64 * (Kv + Kc), max (max νe νc) 1024, by positivity,
    (le_max_right _ _).trans' (by norm_num), fun ν hν δ hδ S t ht ↦ ?_⟩
  have hνe' : νe ≤ ν := ((le_max_left _ _).trans (le_max_left _ _)).trans hν
  have hνc' : νc ≤ ν := ((le_max_right _ _).trans (le_max_left _ _)).trans hν
  have hν1024 : (1024 : ℝ) ≤ ν := (le_max_right _ _).trans hν
  have hδe : δ ≤ νe⁻¹ :=
    hδ.trans (inv_anti₀ (by linarith) ((le_max_left _ _).trans (le_max_left _ _)))
  have hδc : δ ≤ νc⁻¹ :=
    hδ.trans (inv_anti₀ (by linarith) ((le_max_right _ _).trans (le_max_left _ _)))
  have hδ1 : δ ≤ 1 / 1024 := by
    have := hδ.trans (inv_anti₀ (by norm_num)
      (le_max_right _ _ : (1024 : ℝ) ≤ max (max νe νc) 1024))
    simpa using this
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  obtain ⟨hφ, hψ, -⟩ := hS.finiteRankStreams C ht.mem
  set c := S.scale t with hcdef
  set φ₂ : ℝ^2 → ℝ := fun y ↦ S.stream t y - S.remainderStream t y with hφ₂
  set ψ := S.modeStream t with hψdef
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ₂)) 0 with hm
  have hrs : rescaledStrain c φ₂ = -m := partialDeriv_rescaledVelocity_zero_zero hφ
  obtain ⟨hs, hcm, hv, hinc⟩ := hexp ν hνe' δ hδe S t ht
  obtain ⟨hcl, hhol⟩ := hcmp ν hνc' δ hδc S t ht
  obtain ⟨hc0, hcδ⟩ := ht.scale_lt hP (by linarith)
  have hKvδ : 0 ≤ Kv * δ := by positivity
  have hKcδ : 0 ≤ Kc * δ := by positivity
  have hdata : NearVelocityData (rescaledVelocity c φ₂) (planarStreamVelocity ψ)
      (-m - streamStrain ψ) (c * m) (Kv * δ) (Kc * δ) :=
    { nonneg := hKvδ
      error_nonneg := hKcδ
      strain := hs
      quadratic := hcm
      regular := fun y hy1 hy j ↦ by
        have hcy : c * y 1 < 1 := by
          have := (le_abs_self (y 1)).trans ((abs_apply_le_norm y 1).trans hy)
          nlinarith
        have hU := contDiffAt_rescaledVelocity_of_mul_ne hφ.contDiff hcy.ne
        have hψc : ContDiffAt ℝ 2 ψ y :=
          hψ.contDiffOn.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy1)
        refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp y hU, ?_⟩
        fin_cases j
        · have e : (fun z ↦ planarStreamVelocity ψ z 0) = fun z ↦ -(∂[(1 : Fin 2)] ψ) z :=
            funext fun z ↦ planarStreamVelocity_apply_zero _ z
          simp only [Fin.zero_eta]
          rw [e]
          exact (hψc.partialDeriv 1 (k := 1) (by norm_num)).neg
        · have e : (fun z ↦ planarStreamVelocity ψ z 1) = ∂[(0 : Fin 2)] ψ :=
            funext fun z ↦ planarStreamVelocity_apply_one _ z
          simp only [Fin.mk_one]
          rw [e]
          exact hψc.partialDeriv 0 (k := 1) (by norm_num)
      grad0 := fun y hy1 hy ↦ (hv y hy1 hy).1
      grad1 := fun y hy1 hy ↦ (hv y hy1 hy).2.1
      val0 := fun y hy1 hy ↦ (hv y hy1 hy).2.2.1
      val1 := fun y hy1 hy ↦ (hv y hy1 hy).2.2.2.1
      inc := hinc
      close := fun x hx hxR ↦ hcl x hx (by linarith)
      holder := fun x hx z hz hxR hzR ↦ hhol x hx z hz (by linarith) (by linarith) }
  have hexp' := hdata.isVelocityExpansion
  rw [hrs]
  refine ⟨hs.trans (by nlinarith), hexp'.mono (le_of_eq (by ring))⟩

end Euler.BoundaryBlowup
