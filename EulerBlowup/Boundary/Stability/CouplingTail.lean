/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.CouplingTailStream
public import EulerBlowup.Boundary.Stability.CouplingTailHessian
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The tails of the coupling comparison

## Motivation

The couplings of the Euler linearized operator contain the truncated profile `(ω̄₀, θ̄₀)`, those
of the Boussinesq operator the profile `(ω̄, θ̄)`. How large is the part of the coupling
difference that comes from the truncation, in the norms of the energy? (step 4 of the Euler
outline, a part of the comparison of Part I, Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The tails of the couplings (`couplingTail`) are the terms of the coupling difference that
contain the truncation tails `Δω = ω̄₀ - ω̄` and `∇Δθ`, `Δθ = θ̄₀ - θ̄`, of the profile:

`(-ũ·∇Δω + c^E L Δω, -∂ₓ(ũ·∇Δθ) + c^E L ∂ₓΔθ, -∂ᵧ(ũ·∇Δθ) + c^E L₃ ∂ᵧΔθ)`,

with `L = 1 - x ∂ₓ + y ∂ᵧ` and `L₃ = 3 - x ∂ₓ + y ∂ᵧ`. They live where the truncation tails
do, on `|x| ≥ ν`, and their factors, the strain-free planar velocity
`ũ = (U, V) = (-∂₁Ψ + m x₀, ∂₀Ψ - m x₁)` of a half-plane stream of `ω₁` and the 3D strain `c^E`,
are bounded by the energy but not small (`TailStreamBounds`). The smallness comes from the decay
of the tails. On the open upper half-plane, with the point bounds `(a, b)` of a function `f`
meaning `|f| ≤ a` and `|∇f| ≤ b`:

* `ω`: `-ũ·∇Δω + c^E LΔω` has the point bounds `(C ⟨x⟩^s, C ⟨x⟩^{s-1})`,
  `s = max(ᾱ₁, -2/3)`, where `ᾱ₁ < -1/3` is the decay exponent of `ω̄`. It vanishes on the
  vertical axis and costs `ν^{s + 1/7}`.
* `η` and `ξ`: by the product rule, `-∂(ũ·∇Δθ) + c^E L∂Δθ` is the product of the corrected
  Hessian `Eₖₗ = ∂ₗ∂ₖΨ - m (1 - δₖₗ)` of `Ψ` with `∂Δθ`, namely `E₁₀ ∂ₓΔθ - E₀₀ ∂ᵧΔθ` for `η`
  and `E₁₁ ∂ₓΔθ - E₀₁ ∂ᵧΔθ` for `ξ`, plus terms with the point bounds
  `(C ⟨x⟩^{-2/3}, C ⟨x⟩^{-5/3})`. The latter cost `ν^{-2/3 + α_{g,n}}`, the Hessian terms the
  same by the weighted two-point bound (6.62a) of `E` and the decay `|∂Δθ| ≲ ⟨x⟩^{-2/3}`
  (`isComponentBounded_hessian_mul_tail`), with the axis factor of `η` from the vanishing of
  `∂ₓΔθ`, or of `E₀₀ = ∂ₓ²Ψ`, on the vertical axis. The modified weights of `ξ` need no axis
  factor on the support of the tails.

So every component of the tails is `O(ν^{-1/32})` in `Xᵢ`, with a constant that is linear in
the constant `A` of the bounds of the stream
(`exists_isComponentBounded_couplingTail_of_bounds`). At the comparison times of a bootstrap
history these bounds hold with a fixed constant, and `ν^{-1/32} ≤ ν^{-γ}` for `γ ≤ 1/32`
(`exists_isComponentBounded_couplingTail`). The bound of the tails has no term in `δ`: its
smallness comes from `ν` alone.

## Main results

* `exists_isComponentBounded_couplingTail_of_bounds`: there is `K` such that for every `ν ≥ 2`,
  every stream with `TailStreamBounds ψ₁ Ψ m A` and every scale `c` and stream `φ` with
  `|c^E| = |u_x(φ)(0)| ≤ A`, each component of `couplingTail P χ ν c φ ψ₁` is bounded in `Xᵢ` by
  `K A ν^{-1/32}` (all profiles with `P.Spec`, all truncation cutoffs, all streams with the
  bounds; `K` depends on the profile and the cutoff and is not computed).
* `exists_isComponentBounded_couplingTail`: for `γ ≤ 1/32` there are `K` and `ν₁`, chosen before
  `ν`, `δ`, the history and the time, such that at every comparison time with `ν ≥ ν₁` and
  `δ ≤ ν₁⁻¹`, for every half-plane stream `ψ₁` of `ω₁`, each component of the tails at the scale
  `C_l(t)` with the streams `φ₁` and `ψ₁` is bounded in `Xᵢ` by `K (δ + ν^{-γ})` (all profiles
  with `P.Spec`, all data and budgets with the bundle, all bootstrap histories).

## Relations

The tails are `couplingTail` (`CouplingTerms.lean`), built on `vorticityTail` and
`temperatureTail` (`ResidualTailTerms.lean`). The proofs use the point bounds, the regularity,
the parity and the vanishing on `|x| < ν` of these tails (`exists_hasPointBounds_tails`,
`contDiffAt_tails`, `isTangentiallyOdd_vorticityTail`, `isTangentiallyEven_temperatureTail`,
`vorticityTail_eventuallyEq_zero`, all in `ResidualTailTerms.lean`), the criteria
`isComponentBounded_of_pointBounds` and `isComponentBounded_two_of_pointBounds`
(`ResidualTail.lean`), the axis bound `abs_le_mul_of_foot_of_pointBounds`
(`ResidualFarCriteria.lean`), the Hessian criterion `isComponentBounded_hessian_mul_tail`
(`CouplingTailHessian.lean`), and `TailStreamBounds` with `exists_tailStreamBounds`
(`CouplingTailStream.lean`). The point bounds are `PDE.HasPointBounds` of PDEAtlas.

`exists_isComponentBounded_couplingTail` is the corollary of
`exists_isComponentBounded_couplingTail_of_bounds` for the streams of `ω₁`. It is one of the
four terms of the coupling difference in `exists_couplingComparison` (`CouplingEstimate.lean`),
which proves the field `coupling` of `InnerComparisons`. The general form also serves the mode
stream `ψ₂`: `SplitHistory.exists_isComponentBounded_correctedNonlocalDifference`
(`FiniteRankEstimate.lean`) applies it with `SplitHistory.exists_tailStreamBounds_modeStream`,
for the field `finiteRank`.

## What stays open

`P.Spec` is a hypothesis of both theorems, and the bundle `Certificates P D B` of the second.
The bounds `TailStreamBounds` of the stream are a hypothesis of
`exists_isComponentBounded_couplingTail_of_bounds`; they are proved for `ω₁` in
`CouplingTailStream.lean` and for the mode stream in `FiniteRankTailStream.lean`. The constants
`K` and `ν₁` exist and are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.59)-(6.62), Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (partialDerivWithin)
open scoped Topology

set_option linter.missingDocs true

open PDE (partialDeriv_add partialDeriv_congr_nhds partialDeriv_const
  partialDeriv_partialDeriv_comm_at partialDeriv_sub)

open PDE (partialDeriv_coord partialDeriv_mul)

open EuclideanSpace (abs_apply_le_norm)
open Boussinesq.BoundaryBlowup.FrozenProfile (closedUpperHalfPlane_mem_nhds_of_mem)
namespace Euler.BoundaryBlowup

/-! ### Power point bounds -/

/-- The point bounds `(a ⟨x⟩^p, a ⟨x⟩^{p-1})`. -/
private def IsPowBound (f : ℝ^2 → ℝ) (x : ℝ^2) (a p : ℝ) : Prop :=
  PDE.HasPointBounds f x (a * (1 + ‖x‖) ^ p) (a * (1 + ‖x‖) ^ (p - 1))

namespace IsPowBound

variable {f g : ℝ^2 → ℝ} {x : ℝ^2} {a b p q : ℝ}

private theorem nonneg (h : IsPowBound f x a p) : 0 ≤ a := by
  have h0 := PDE.HasPointBounds.value_nonneg h
  have ht : 0 < (1 + ‖x‖) ^ p := Real.rpow_pos_of_pos (one_add_norm_pos x) p
  exact nonneg_of_mul_nonneg_left h0 ht

private theorem mono (h : IsPowBound f x a p) (hab : a ≤ b) (hpq : p ≤ q) :
    IsPowBound f x b q := by
  have ha := h.nonneg
  have e1 : (1 + ‖x‖) ^ p ≤ (1 + ‖x‖) ^ q :=
    Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x) hpq
  have e2 : (1 + ‖x‖) ^ (p - 1) ≤ (1 + ‖x‖) ^ (q - 1) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x) (by linarith)
  have p1 : 0 ≤ (1 + ‖x‖) ^ q := Real.rpow_nonneg (one_add_norm_pos x).le _
  have p2 : 0 ≤ (1 + ‖x‖) ^ (q - 1) := Real.rpow_nonneg (one_add_norm_pos x).le _
  refine PDE.HasPointBounds.mono h ?_ ?_
  · calc a * (1 + ‖x‖) ^ p ≤ a * (1 + ‖x‖) ^ q := mul_le_mul_of_nonneg_left e1 ha
      _ ≤ b * (1 + ‖x‖) ^ q := mul_le_mul_of_nonneg_right hab p1
  · calc a * (1 + ‖x‖) ^ (p - 1) ≤ a * (1 + ‖x‖) ^ (q - 1) := mul_le_mul_of_nonneg_left e2 ha
      _ ≤ b * (1 + ‖x‖) ^ (q - 1) := mul_le_mul_of_nonneg_right hab p2

private theorem mul (hf : IsPowBound f x a p) (hg : IsPowBound g x b q) :
    IsPowBound (fun y ↦ f y * g y) x (2 * a * b) (p + q) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  have ht := one_add_norm_pos x
  have e1 : (1 + ‖x‖) ^ p * (1 + ‖x‖) ^ q = (1 + ‖x‖) ^ (p + q) := (Real.rpow_add ht p q).symm
  have e2 : (1 + ‖x‖) ^ p * (1 + ‖x‖) ^ (q - 1) = (1 + ‖x‖) ^ (p + q - 1) := by
    rw [← Real.rpow_add ht]; ring_nf
  have e3 : (1 + ‖x‖) ^ q * (1 + ‖x‖) ^ (p - 1) = (1 + ‖x‖) ^ (p + q - 1) := by
    rw [← Real.rpow_add ht]; ring_nf
  have p0 : 0 ≤ (1 + ‖x‖) ^ (p + q) := Real.rpow_nonneg ht.le _
  refine PDE.HasPointBounds.mono (PDE.HasPointBounds.mul hf hg) ?_ ?_
  · calc a * (1 + ‖x‖) ^ p * (b * (1 + ‖x‖) ^ q) = a * b * (1 + ‖x‖) ^ (p + q) := by
          rw [← e1]; ring
      _ ≤ 2 * a * b * (1 + ‖x‖) ^ (p + q) := by nlinarith [mul_nonneg (mul_nonneg ha hb) p0]
  · refine le_of_eq ?_
    calc a * (1 + ‖x‖) ^ p * (b * (1 + ‖x‖) ^ (q - 1)) +
          b * (1 + ‖x‖) ^ q * (a * (1 + ‖x‖) ^ (p - 1)) =
          a * b * ((1 + ‖x‖) ^ p * (1 + ‖x‖) ^ (q - 1)) +
            a * b * ((1 + ‖x‖) ^ q * (1 + ‖x‖) ^ (p - 1)) := by ring
      _ = 2 * a * b * (1 + ‖x‖) ^ (p + q - 1) := by rw [e2, e3]; ring

private theorem add (hf : IsPowBound f x a p) (hg : IsPowBound g x b p) :
    IsPowBound (fun y ↦ f y + g y) x (a + b) p := by
  refine PDE.HasPointBounds.mono (PDE.HasPointBounds.add hf hg) (le_of_eq (by ring))
    (le_of_eq (by ring))

private theorem sub (hf : IsPowBound f x a p) (hg : IsPowBound g x b p) :
    IsPowBound (fun y ↦ f y - g y) x (a + b) p := by
  refine PDE.HasPointBounds.mono (PDE.HasPointBounds.sub hf hg) (le_of_eq (by ring))
    (le_of_eq (by ring))

private theorem neg (hf : IsPowBound f x a p) : IsPowBound (fun y ↦ -f y) x a p :=
  PDE.HasPointBounds.neg hf

private theorem const_mul (hf : IsPowBound f x a p) (c : ℝ) :
    IsPowBound (fun y ↦ c * f y) x (|c| * a) p := by
  refine PDE.HasPointBounds.mono (PDE.HasPointBounds.const_mul hf c) (le_of_eq (by ring))
    (le_of_eq (by ring))

private theorem coord (j : Fin 2) (x : ℝ^2) : IsPowBound (fun y : ℝ^2 ↦ y j) x 1 1 := by
  refine PDE.HasPointBounds.mono (hasPointBounds_coord j x) ?_ ?_
  · rw [Real.rpow_one, one_mul]
    exact (abs_apply_le_norm x j).trans (by linarith [norm_nonneg x])
  · rw [sub_self, Real.rpow_zero, mul_one]

private theorem of_hasPointBounds {q : ℝ}
    (h : PDE.HasPointBounds f x (a * (1 + ‖x‖) ^ p) (a * (1 + ‖x‖) ^ q)) (hq : q = p - 1) :
    IsPowBound f x a p := by
  unfold IsPowBound; rw [← hq]; exact h

end IsPowBound

/-! ### The strain-free planar velocity of `ω₁` -/

/-- `U = -∂₁Ψ + m x₀`, the horizontal strain-free planar velocity of `Ψ` with strain `-m`. -/
private def tailU (Ψ : ℝ^2 → ℝ) (m : ℝ) (y : ℝ^2) : ℝ := -(∂[1] Ψ) y + m * y 0

/-- `V = ∂₀Ψ - m x₁`, the vertical strain-free planar velocity of `Ψ` with strain `-m`. -/
private def tailV (Ψ : ℝ^2 → ℝ) (m : ℝ) (y : ℝ^2) : ℝ := (∂[0] Ψ) y - m * y 1

/-- The corrected Hessian `Eₖₗ = ∂ₗ∂ₖΨ - m (1 - δₖₗ)`. -/
private def tailE (Ψ : ℝ^2 → ℝ) (m : ℝ) (k l : Fin 2) (y : ℝ^2) : ℝ :=
  (∂[l] (∂[k] Ψ)) y - m * (if k = l then 0 else 1)

namespace TailStreamBounds

variable {ψ₁ Ψ : ℝ^2 → ℝ} {m A : ℝ}

private theorem contDiffAt' (h : TailStreamBounds ψ₁ Ψ m A) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    ContDiffAt ℝ 2 Ψ y :=
  h.contDiffOn.contDiffAt (closedUpperHalfPlane_mem_nhds_of_mem hy)

private theorem differentiableAt_partialDeriv (h : TailStreamBounds ψ₁ Ψ m A) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (k : Fin 2) : DifferentiableAt ℝ (∂[k] Ψ) y :=
  ((h.contDiffAt' hy).partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)

private theorem strainFreeVelocity_u_eq (h : TailStreamBounds ψ₁ Ψ m A) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) : strainFreeVelocity ψ₁ .u y = tailU Ψ m y := by
  have hev : ψ₁ =ᶠ[𝓝 y] Ψ :=
    Filter.mem_of_superset (closedUpperHalfPlane_mem_nhds_of_mem hy) fun z hz ↦ h.eqOn hz
  simp only [strainFreeVelocity, tailU]
  rw [PDE.partialDerivWithin_of_mem_nhds 1 (closedUpperHalfPlane_mem_nhds_of_mem hy),
    partialDeriv_congr_nhds 1 hev,
    h.streamStrain_eq]
  ring

private theorem strainFreeVelocity_v_eq (h : TailStreamBounds ψ₁ Ψ m A) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) : strainFreeVelocity ψ₁ .v y = tailV Ψ m y := by
  have hev : ψ₁ =ᶠ[𝓝 y] Ψ :=
    Filter.mem_of_superset (closedUpperHalfPlane_mem_nhds_of_mem hy) fun z hz ↦ h.eqOn hz
  simp only [strainFreeVelocity, tailV]
  rw [PDE.partialDerivWithin_of_mem_nhds 0 (closedUpperHalfPlane_mem_nhds_of_mem hy),
    partialDeriv_congr_nhds 0 hev,
    h.streamStrain_eq]
  ring

private theorem differentiableAt_tailU (h : TailStreamBounds ψ₁ Ψ m A) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) : DifferentiableAt ℝ (tailU Ψ m) y :=
  (h.differentiableAt_partialDeriv hy 1).neg.add
    ((differentiableAt_const m).mul (differentiableAt_apply_coord 0 y))

private theorem differentiableAt_tailV (h : TailStreamBounds ψ₁ Ψ m A) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) : DifferentiableAt ℝ (tailV Ψ m) y :=
  (h.differentiableAt_partialDeriv hy 0).sub
    ((differentiableAt_const m).mul (differentiableAt_apply_coord 1 y))

private theorem partialDeriv_tailU (h : TailStreamBounds ψ₁ Ψ m A) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (k : Fin 2) :
    (∂[k] (tailU Ψ m)) y = -(∂[k] (∂[1] Ψ)) y + m * (if k = 0 then 1 else 0) := by
  have h1 : DifferentiableAt ℝ (fun z ↦ -(∂[1] Ψ) z) y :=
    (h.differentiableAt_partialDeriv hy 1).neg
  have hc : DifferentiableAt ℝ (fun z : ℝ^2 ↦ m * z 0) y :=
    (differentiableAt_const m).mul (differentiableAt_apply_coord 0 y)
  change (∂[k] (fun z ↦ -(∂[1] Ψ) z + m * z 0)) y = _
  rw [partialDeriv_add h1 hc, congrFun (PDE.partialDeriv_neg_fun k) y,
    congrFun (PDE.partialDeriv_const_mul_fun m k) y, partialDeriv_coord]

private theorem partialDeriv_tailV (h : TailStreamBounds ψ₁ Ψ m A) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (k : Fin 2) :
    (∂[k] (tailV Ψ m)) y = (∂[k] (∂[0] Ψ)) y - m * (if k = 1 then 1 else 0) := by
  have h1 := h.differentiableAt_partialDeriv hy 0
  have hc : DifferentiableAt ℝ (fun z : ℝ^2 ↦ m * z 1) y :=
    (differentiableAt_const m).mul (differentiableAt_apply_coord 1 y)
  change (∂[k] (fun z ↦ (∂[0] Ψ) z - m * z 1)) y = _
  rw [partialDeriv_sub h1 hc, congrFun (PDE.partialDeriv_const_mul_fun m k) y,
    partialDeriv_coord]

/-- The point bounds of `U`: `(3A ⟨x⟩, 3A)`. -/
private theorem isPowBound_tailU (h : TailStreamBounds ψ₁ Ψ m A) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) : IsPowBound (tailU Ψ m) x (3 * A) 1 := by
  have hA := h.nonneg
  have hx0 : |x 0| ≤ 1 + ‖x‖ := (abs_apply_le_norm x 0).trans (by linarith [norm_nonneg x])
  refine ⟨h.differentiableAt_tailU hx, ?_, ?_⟩
  · rw [Real.rpow_one]
    have h1 := h.abs_partialDeriv_one_le x hx
    have hm := h.abs_coeff_le
    calc |tailU Ψ m x| ≤ |(∂[1] Ψ) x| + |m| * |x 0| := by
          unfold tailU; rw [← abs_mul]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      _ ≤ A * |x 0| + A * |x 0| := add_le_add h1 (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
      _ ≤ 3 * A * (1 + ‖x‖) := by nlinarith [abs_nonneg (x 0)]
  · rw [sub_self, Real.rpow_zero, mul_one]
    refine (norm_fderiv_le_abs_add_abs _ x).trans ?_
    rw [h.partialDeriv_tailU hx 0, h.partialDeriv_tailU hx 1]
    have a1 := h.abs_hessian_le x hx 1 0
    have a2 := h.abs_hessian_le x hx 1 1
    have hm := h.abs_coeff_le
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_one, mul_zero, add_zero]
    calc |-(∂[0] (∂[1] Ψ)) x + m| + |-(∂[1] (∂[1] Ψ)) x| ≤ (A + A) + A := by
          rw [abs_neg]; exact add_le_add ((abs_add_le _ _).trans (by rw [abs_neg]; linarith)) a2
      _ = 3 * A := by ring

/-- The point bounds of `V`: `(3A ⟨x⟩, 3A)`. -/
private theorem isPowBound_tailV (h : TailStreamBounds ψ₁ Ψ m A) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) : IsPowBound (tailV Ψ m) x (3 * A) 1 := by
  have hA := h.nonneg
  have hx1 : |x 1| ≤ 1 + ‖x‖ := (abs_apply_le_norm x 1).trans (by linarith [norm_nonneg x])
  have hx1' : 0 < x 1 := hx
  refine ⟨h.differentiableAt_tailV hx, ?_, ?_⟩
  · rw [Real.rpow_one]
    have h0 := h.abs_partialDeriv_zero_le x hx
    have hm := h.abs_coeff_le
    calc |tailV Ψ m x| ≤ |(∂[0] Ψ) x| + |m| * |x 1| := by
          unfold tailV; rw [← abs_mul]; exact abs_sub _ _
      _ ≤ A * |x 1| + A * |x 1| := by
          rw [abs_of_pos hx1']
          exact add_le_add h0 (mul_le_mul_of_nonneg_right hm hx1'.le)
      _ ≤ 3 * A * (1 + ‖x‖) := by nlinarith [abs_nonneg (x 1)]
  · rw [sub_self, Real.rpow_zero, mul_one]
    refine (norm_fderiv_le_abs_add_abs _ x).trans ?_
    rw [h.partialDeriv_tailV hx 0, h.partialDeriv_tailV hx 1]
    have a1 := h.abs_hessian_le x hx 0 0
    have a2 := h.abs_hessian_le x hx 0 1
    have hm := h.abs_coeff_le
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, mul_one, mul_zero, sub_zero]
    calc |(∂[0] (∂[0] Ψ)) x| + |(∂[1] (∂[0] Ψ)) x - m| ≤ A + (A + A) :=
          add_le_add a1 ((abs_sub _ _).trans (by linarith))
      _ = 3 * A := by ring

end TailStreamBounds

/-! ### The components of the tails on the open upper half-plane -/

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c : ℝ} {φ : ℝ^2 → ℝ}

/-- The vorticity component `-(U ∂₀Δω + V ∂₁Δω) + c^E (Δω - x₀ ∂₀Δω + x₁ ∂₁Δω)`. -/
private def tailOmega (Ψ : ℝ^2 → ℝ) (m : ℝ) (Δ : ℝ^2 → ℝ) (cE : ℝ) (y : ℝ^2) : ℝ :=
  -(tailU Ψ m y * (∂[0] Δ) y + tailV Ψ m y * (∂[1] Δ) y) +
    cE * (Δ y - y 0 * (∂[0] Δ) y + y 1 * (∂[1] Δ) y)

/-- The terms of the `η` component without the Hessian of `Ψ`. -/
private def tailEtaSmooth (Ψ : ℝ^2 → ℝ) (m : ℝ) (T : ℝ^2 → ℝ) (cE : ℝ) (y : ℝ^2) : ℝ :=
  -(tailU Ψ m y * (∂[0] (∂[0] T)) y + tailV Ψ m y * (∂[0] (∂[1] T)) y) +
    cE * ((∂[0] T) y - y 0 * (∂[0] (∂[0] T)) y + y 1 * (∂[1] (∂[0] T)) y)

/-- The terms of the `ξ` component without the Hessian of `Ψ`. -/
private def tailXiSmooth (Ψ : ℝ^2 → ℝ) (m : ℝ) (T : ℝ^2 → ℝ) (cE : ℝ) (y : ℝ^2) : ℝ :=
  -(tailU Ψ m y * (∂[1] (∂[0] T)) y + tailV Ψ m y * (∂[1] (∂[1] T)) y) +
    cE * (3 * (∂[1] T) y - y 0 * (∂[0] (∂[1] T)) y + y 1 * (∂[1] (∂[1] T)) y)

namespace TailStreamBounds

variable {ψ₁ Ψ : ℝ^2 → ℝ} {m A : ℝ}

/-- The transport by `ũ` is the transport by `(U, V)` near a point of the open half-plane. -/
private theorem transportTerm_eventuallyEq (h : TailStreamBounds ψ₁ Ψ m A) (f : ℝ^2 → ℝ)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) f =ᶠ[𝓝 x]
      fun y ↦ tailU Ψ m y * (∂[0] f) y + tailV Ψ m y * (∂[1] f) y := by
  filter_upwards [isOpen_upperHalfPlane.mem_nhds hx] with y hy
  simp only [transportTerm]
  rw [h.strainFreeVelocity_u_eq hy, h.strainFreeVelocity_v_eq hy,
    PDE.partialDerivWithin_of_mem_nhds 0 (closedUpperHalfPlane_mem_nhds_of_mem hy),
    PDE.partialDerivWithin_of_mem_nhds 1 (closedUpperHalfPlane_mem_nhds_of_mem hy)]

/-- The vorticity component of the tails on the open half-plane. -/
private theorem couplingTail_omega_eq (h : TailStreamBounds ψ₁ Ψ m A) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    (couplingTail P χ ν c φ ψ₁).omega x =
      tailOmega Ψ m (vorticityTail P χ ν) (rescaledStrain c φ) x := by
  simp only [couplingTail, tailOmega]
  rw [(h.transportTerm_eventuallyEq (vorticityTail P χ ν) hx).self_of_nhds]

/-- Product rule for the transport by `(U, V)`. -/
private theorem partialDeriv_transport (h : TailStreamBounds ψ₁ Ψ m A) {f : ℝ^2 → ℝ}
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) (hf : ContDiffAt ℝ 2 f x) (k : Fin 2) :
    (∂[k] (transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) f)) x =
      (∂[k] (tailU Ψ m)) x * (∂[0] f) x + tailU Ψ m x * (∂[k] (∂[0] f)) x +
        ((∂[k] (tailV Ψ m)) x * (∂[1] f) x + tailV Ψ m x * (∂[k] (∂[1] f)) x) := by
  have hd : ∀ j : Fin 2, DifferentiableAt ℝ (∂[j] f) x := fun j ↦
    (hf.partialDeriv j (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have dU := h.differentiableAt_tailU hx
  have dV := h.differentiableAt_tailV hx
  have p0 : DifferentiableAt ℝ (fun y ↦ tailU Ψ m y * (∂[0] f) y) x := dU.mul (hd 0)
  have p1 : DifferentiableAt ℝ (fun y ↦ tailV Ψ m y * (∂[1] f) y) x := dV.mul (hd 1)
  rw [partialDeriv_congr_nhds k (h.transportTerm_eventuallyEq f hx),
    partialDeriv_add p0 p1, partialDeriv_mul dU (hd 0), partialDeriv_mul dV (hd 1)]

/-- The `η` component of the tails on the open half-plane: the Hessian terms
`E₁₀ ∂₀Δθ - E₀₀ ∂₁Δθ` plus the smooth terms. -/
private theorem couplingTail_eta_eq (h : TailStreamBounds ψ₁ Ψ m A) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (hT : ContDiffAt ℝ 2 (temperatureTail P χ ν) x) :
    (couplingTail P χ ν c φ ψ₁).eta x =
      (tailE Ψ m 1 0 x * (∂[0] (temperatureTail P χ ν)) x -
          tailE Ψ m 0 0 x * (∂[1] (temperatureTail P χ ν)) x) +
        tailEtaSmooth Ψ m (temperatureTail P χ ν) (rescaledStrain c φ) x := by
  simp only [couplingTail, tailEtaSmooth, tailE]
  rw [h.partialDeriv_transport hx hT 0, h.partialDeriv_tailU hx 0, h.partialDeriv_tailV hx 0]
  simp only [Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, mul_zero, sub_zero]
  ring

/-- The `ξ` component of the tails on the open half-plane: the Hessian terms
`E₁₁ ∂₀Δθ - E₀₁ ∂₁Δθ` plus the smooth terms. -/
private theorem couplingTail_xi_eq (h : TailStreamBounds ψ₁ Ψ m A) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (hT : ContDiffAt ℝ 2 (temperatureTail P χ ν) x) :
    (couplingTail P χ ν c φ ψ₁).xi x =
      (tailE Ψ m 1 1 x * (∂[0] (temperatureTail P χ ν)) x -
          tailE Ψ m 0 1 x * (∂[1] (temperatureTail P χ ν)) x) +
        tailXiSmooth Ψ m (temperatureTail P χ ν) (rescaledStrain c φ) x := by
  simp only [couplingTail, tailXiSmooth, tailE]
  rw [h.partialDeriv_transport hx hT 1, h.partialDeriv_tailU hx 1, h.partialDeriv_tailV hx 1]
  simp only [Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, mul_zero, sub_zero,
    add_zero]
  ring

end TailStreamBounds

/-! ### The terms with point bounds -/

namespace TailStreamBounds

variable {ψ₁ Ψ : ℝ^2 → ℝ} {m A : ℝ}

/-- Point bounds of the vorticity component `(17 A C ⟨x⟩^α, …)` from the bounds of `Δω`. -/
private theorem isPowBound_tailOmega (h : TailStreamBounds ψ₁ Ψ m A) {cE C α : ℝ}
    (hcE : |cE| ≤ A) {Δ : ℝ^2 → ℝ} {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (h0 : IsPowBound Δ x C α) (h1 : ∀ i : Fin 2, IsPowBound (∂[i] Δ) x C (α - 1)) :
    IsPowBound (tailOmega Ψ m Δ cE) x (17 * A * C) α := by
  have hA := h.nonneg
  have hC := h0.nonneg
  have e : ∀ {f : ℝ^2 → ℝ} {a : ℝ}, IsPowBound f x a (1 + (α - 1)) → IsPowBound f x a α :=
    fun hf ↦ hf.mono le_rfl (by linarith)
  have a := e ((h.isPowBound_tailU hx).mul (h1 0))
  have b := e ((h.isPowBound_tailV hx).mul (h1 1))
  have c1 := e ((IsPowBound.coord 0 x).mul (h1 0))
  have c2 := e ((IsPowBound.coord 1 x).mul (h1 1))
  have hL := ((h0.sub c1).add c2).const_mul cE
  refine ((a.add b).neg.add hL).mono ?_ le_rfl
  have : |cE| * (C + 2 * 1 * C + 2 * 1 * C) ≤ A * (5 * C) := by
    rw [show C + 2 * 1 * C + 2 * 1 * C = 5 * C by ring]
    exact mul_le_mul_of_nonneg_right hcE (by positivity)
  nlinarith

/-- The smooth temperature tail in either coordinate, given a leading gradient bound `K`. -/
private theorem isPowBound_tailSmooth (h : TailStreamBounds ψ₁ Ψ m A) (j : Fin 2) {cE C K : ℝ}
    {g : ℝ^2 → ℝ}
    (hcE : |cE| ≤ A) {T : ℝ^2 → ℝ} {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hg : IsPowBound g x K (-(2 / 3)))
    (h2 : ∀ i j : Fin 2, IsPowBound (∂[j] (∂[i] T)) x C (-(5 / 3))) :
    IsPowBound (fun y ↦
      -(tailU Ψ m y * (∂[j] (∂[0] T)) y + tailV Ψ m y * (∂[j] (∂[1] T)) y) +
        cE * (g y - y 0 * (∂[0] (∂[j] T)) y + y 1 * (∂[1] (∂[j] T)) y)) x
        (A * (K + 16 * C)) (-(2 / 3)) := by
  have hA := h.nonneg
  have hC := (h2 0 0).nonneg
  have e : ∀ {f : ℝ^2 → ℝ} {a : ℝ}, IsPowBound f x a (1 + (-(5 / 3))) →
      IsPowBound f x a (-(2 / 3)) := fun hf ↦ hf.mono le_rfl (by norm_num)
  have a := e ((h.isPowBound_tailU hx).mul (h2 0 j))
  have b := e ((h.isPowBound_tailV hx).mul (h2 1 j))
  have c1 := e ((IsPowBound.coord 0 x).mul (h2 j 0))
  have c2 := e ((IsPowBound.coord 1 x).mul (h2 j 1))
  have hL := ((hg.sub c1).add c2).const_mul cE
  refine ((a.add b).neg.add hL).mono ?_ le_rfl
  have hK := hg.nonneg
  have := mul_le_mul_of_nonneg_right hcE (show 0 ≤ K + 2 * 1 * C + 2 * 1 * C by positivity)
  nlinarith

/-- Point bounds of the smooth part of `η` `(17 A C ⟨x⟩^{-2/3}, …)` from the bounds of `∂Δθ`. -/
private theorem isPowBound_tailEtaSmooth (h : TailStreamBounds ψ₁ Ψ m A) {cE C : ℝ}
    (hcE : |cE| ≤ A) {T : ℝ^2 → ℝ} {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (h1 : ∀ i : Fin 2, IsPowBound (∂[i] T) x C (-(2 / 3)))
    (h2 : ∀ i j : Fin 2, IsPowBound (∂[j] (∂[i] T)) x C (-(5 / 3))) :
    IsPowBound (tailEtaSmooth Ψ m T cE) x (17 * A * C) (-(2 / 3)) := by
  rw [show 17 * A * C = A * (C + 16 * C) by ring]
  exact h.isPowBound_tailSmooth 0 hcE hx (h1 0) h2

/-- Point bounds of the smooth part of `ξ` `(19 A C ⟨x⟩^{-2/3}, …)` from the bounds of `∂Δθ`. -/
private theorem isPowBound_tailXiSmooth (h : TailStreamBounds ψ₁ Ψ m A) {cE C : ℝ}
    (hcE : |cE| ≤ A) {T : ℝ^2 → ℝ} {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (h1 : ∀ i : Fin 2, IsPowBound (∂[i] T) x C (-(2 / 3)))
    (h2 : ∀ i j : Fin 2, IsPowBound (∂[j] (∂[i] T)) x C (-(5 / 3))) :
    IsPowBound (tailXiSmooth Ψ m T cE) x (19 * A * C) (-(2 / 3)) := by
  rw [show 19 * A * C = A * (|(3 : ℝ)| * C + 16 * C) by norm_num; ring]
  exact h.isPowBound_tailSmooth 1 hcE hx ((h1 1).const_mul 3) h2

end TailStreamBounds

/-! ### The components of the tails in `Xᵢ` -/

/-- A function vanishing on the vertical axis of the open half-plane, differentiable at a point
`p` of it, has `∂₁f(p) = 0`. -/
private theorem partialDeriv_one_eq_zero_of_axis' {f : ℝ^2 → ℝ}
    (hf : ∀ q : ℝ^2, q 0 = 0 → 0 < q 1 → f q = 0) {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 < p 1)
    (hd : DifferentiableAt ℝ f p) : (∂[1] f) p = 0 := by
  have hray : ∀ τ : ℝ, 0 ≤ τ →
      p + τ • EuclideanSpace.single 1 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
        f (p + τ • EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
    intro τ hτ
    refine ⟨mem_univ _, hf _ (by simp [hp0]) ?_⟩
    have : (p + τ • EuclideanSpace.single 1 (1 : ℝ) : ℝ^2) 1 = p 1 + τ := by simp
    rw [this]; linarith
  have h := PDE.fderivWithin_apply_eq_zero_of_ray hray hd.differentiableWithinAt
  rw [fderivWithin_univ] at h
  exact h

namespace TailStreamBounds

variable {ψ₁ Ψ : ℝ^2 → ℝ} {m A : ℝ}

/-- `U` vanishes on the vertical axis. -/
private theorem tailU_axis (h : TailStreamBounds ψ₁ Ψ m A) {p : ℝ^2} (hp0 : p 0 = 0)
    (hp1 : 0 < p 1) : tailU Ψ m p = 0 := by
  have hd := (h.contDiffAt' (show p ∈ upperHalfPlane from hp1)).differentiableAt (by norm_num)
  simp only [tailU, h.odd.partialDeriv_one_eq_zero hp0 hp1.le hd, hp0, mul_zero, neg_zero,
    add_zero]

/-- The vorticity component vanishes on the vertical axis. -/
private theorem tailOmega_axis (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    (h : TailStreamBounds ψ₁ Ψ m A) (cE : ℝ) {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 < p 1) :
    tailOmega Ψ m (vorticityTail P χ ν) cE p = 0 := by
  have hc := (contDiffAt_tails hP hχ hν (show p ∈ upperHalfPlane from hp1)).1
  have hodd := isTangentiallyOdd_vorticityTail (P := P) (χ := χ) (ν := ν) hP
  have h1 : (∂[1] (vorticityTail P χ ν)) p = 0 :=
    hodd.partialDeriv_one_eq_zero hp0 hp1.le (hc.differentiableAt (by norm_num))
  have h0 : vorticityTail P χ ν p = 0 := hodd.apply_eq_zero hp0 hp1.le
  simp only [tailOmega, h.tailU_axis hp0 hp1, h1, h0, hp0]
  ring

/-- The smooth part of `η` vanishes on the vertical axis. -/
private theorem tailEtaSmooth_axis (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    (h : TailStreamBounds ψ₁ Ψ m A) (cE : ℝ) {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 < p 1) :
    tailEtaSmooth Ψ m (temperatureTail P χ ν) cE p = 0 := by
  have hT : ∀ q : ℝ^2, 0 < q 1 → ContDiffAt ℝ 4 (temperatureTail P χ ν) q := fun q hq ↦
    (contDiffAt_tails hP hχ hν (show q ∈ upperHalfPlane from hq)).2
  have heven := isTangentiallyEven_temperatureTail (P := P) (χ := χ) (ν := ν) hP
  have hx0 : ∀ q : ℝ^2, q 0 = 0 → 0 < q 1 → (∂[0] (temperatureTail P χ ν)) q = 0 :=
    fun q hq0 hq1 ↦ heven.partialDeriv_zero_eq_zero hq0 hq1.le
      ((hT q hq1).differentiableAt (by norm_num))
  have hd0 : DifferentiableAt ℝ (∂[0] (temperatureTail P χ ν)) p :=
    ((hT p hp1).partialDeriv 0 (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have h10 : (∂[1] (∂[0] (temperatureTail P χ ν))) p = 0 :=
    partialDeriv_one_eq_zero_of_axis' hx0 hp0 hp1 hd0
  have hcomm : (∂[0] (∂[1] (temperatureTail P χ ν))) p =
      (∂[1] (∂[0] (temperatureTail P χ ν))) p :=
    partialDeriv_partialDeriv_comm_at 0 1 ((hT p hp1).of_le (by norm_num))
  simp only [tailEtaSmooth, h.tailU_axis hp0 hp1, hcomm, h10, hx0 p hp0 hp1, hp0]
  ring

end TailStreamBounds

/-- `x₀ ⟨x⟩^{-5/3} ≤ x₀^{1/2} ν^{-1/2}` for `0 < x₀ ≤ ⟨x⟩` and `ν ≤ ⟨x⟩`, `ν ≥ 1`. -/
private theorem mul_rpow_le_sqrt_mul {x₀ t ν : ℝ} (h0 : 0 < x₀) (hxt : x₀ ≤ t) (hν : 1 ≤ ν)
    (hνt : ν ≤ t) : x₀ * t ^ (-(5 / 3) : ℝ) ≤ x₀ ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2) : ℝ) := by
  have ht0 : 0 < t := by linarith
  have e1 : x₀ = x₀ ^ (1 / 2 : ℝ) * x₀ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have e2 : t ^ (1 / 2 : ℝ) * t ^ (-(5 / 3) : ℝ) = t ^ (-(7 / 6) : ℝ) := by
    rw [← Real.rpow_add ht0]; norm_num
  have h3 : t ^ (-(7 / 6) : ℝ) ≤ ν ^ (-(1 / 2) : ℝ) :=
    calc t ^ (-(7 / 6) : ℝ) ≤ t ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ ν ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) hνt (by norm_num)
  have hs : 0 ≤ x₀ ^ (1 / 2 : ℝ) := Real.rpow_nonneg h0.le _
  calc x₀ * t ^ (-(5 / 3) : ℝ) = x₀ ^ (1 / 2 : ℝ) * (x₀ ^ (1 / 2 : ℝ) * t ^ (-(5 / 3) : ℝ)) := by
        nth_rewrite 1 [e1]; ring
    _ ≤ x₀ ^ (1 / 2 : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ (-(5 / 3) : ℝ)) := by
        gcongr
    _ = x₀ ^ (1 / 2 : ℝ) * t ^ (-(7 / 6) : ℝ) := by rw [e2]
    _ ≤ x₀ ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2) : ℝ) := by gcongr

/-- The point bounds of the truncation tails at a fixed `ν`, uniform in `ν ≥ 1`. -/
private structure TailBounds (P : FrozenProfile) (χ : ℝ → ℝ) (ν C : ℝ) : Prop where
  nonneg : 0 ≤ C
  vort : ∀ x ∈ upperHalfPlane, IsPowBound (vorticityTail P χ ν) x C P.farFieldExponent
  vort_deriv : ∀ x ∈ upperHalfPlane, ∀ j : Fin 2,
    IsPowBound (∂[j] (vorticityTail P χ ν)) x C (P.farFieldExponent - 1)
  temp : ∀ x ∈ upperHalfPlane, ∀ j : Fin 2, PDE.HasPointBounds (∂[j] (temperatureTail P χ ν)) x
    (C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ))
  temp_deriv : ∀ x ∈ upperHalfPlane, ∀ j k : Fin 2,
    IsPowBound (∂[k] (∂[j] (temperatureTail P χ ν))) x C (-(5 / 3))

private theorem exists_tailBounds (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C, ∀ ν, 1 ≤ ν → TailBounds P χ ν C := by
  obtain ⟨C, hC0, hC⟩ := exists_hasPointBounds_tails hP hχ
  exact ⟨C, fun ν hν ↦ ⟨hC0, fun x hx ↦ (hC ν hν x hx).1,
    fun x hx j ↦ IsPowBound.of_hasPointBounds ((hC ν hν x hx).2.1 j) (by ring),
    fun x hx j ↦ (hC ν hν x hx).2.2.1 j,
    fun x hx j k ↦ IsPowBound.of_hasPointBounds ((hC ν hν x hx).2.2.2 j k) (by norm_num)⟩⟩

private theorem TailBounds.temp' {C : ℝ} (hB : TailBounds P χ ν C) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (j : Fin 2) :
    IsPowBound (∂[j] (temperatureTail P χ ν)) x C (-(2 / 3)) :=
  IsPowBound.of_hasPointBounds (hB.temp x hx j) (by norm_num)

namespace TailStreamBounds

variable {ψ₁ Ψ : ℝ^2 → ℝ} {m A : ℝ}

private theorem abs_tailE_le (h : TailStreamBounds ψ₁ Ψ m A) (k l : Fin 2) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) : |tailE Ψ m k l x| ≤ 2 * A := by
  have h1 := h.abs_hessian_le x hx k l
  have hm := h.abs_coeff_le
  have : |m * (if k = l then 0 else 1)| ≤ A := by
    split_ifs <;> simp only [mul_zero, mul_one, abs_zero] <;> linarith [h.nonneg]
  unfold tailE
  calc _ ≤ |(∂[l] (∂[k] Ψ)) x| + |m * (if k = l then 0 else 1)| := abs_sub _ _
    _ ≤ 2 * A := by linarith

/-- The Hessian terms of `η`, `ξ` in `Xᵢ`. -/
private theorem isComponentBounded_tailE_mul (h : TailStreamBounds ψ₁ Ψ m A)
    (hχ : IsTruncationCutoff χ) {C : ℝ} (hν : 2 ≤ ν) (hB : TailBounds P χ ν C) (k l j : Fin 2)
    (i : Fin 3) (hax : ∀ x ∈ quadrant, ν ≤ ‖x‖ → (i ≠ 2 ∨ ‖x‖ < ν / 2) →
      |tailE Ψ m k l x * (∂[j] (temperatureTail P χ ν)) x| ≤
        16 * A * C * ν ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ)) :
    IsComponentBounded ν i (fun y ↦ tailE Ψ m k l y * (∂[j] (temperatureTail P χ ν)) y)
      (48 * (2 * A * C * ν ^ (envelopeExponent i - 2 / 3) + 16 * A * C * ν ^ (-(1 / 2) : ℝ)) +
        holderGapBound i * (1000 * A * C * ν ^ (-(1 / 3) : ℝ))) := by
  have hν0 : 0 < ν := by linarith
  have hA := h.nonneg
  have hC0 := hB.nonneg
  have hg0 : ∀ x : ℝ^2, ‖x‖ < ν → ∂[j] (temperatureTail P χ ν) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    fun x hx ↦ partialDeriv_eventuallyEq_zero (vorticityTail_eventuallyEq_zero hχ hν0 hx).2 j
  have hc := isComponentBounded_hessian_mul_tail hν i (E := tailE Ψ m k l) (by positivity) hC0
    (by positivity : 0 ≤ 16 * A * C * ν ^ (-(1 / 2) : ℝ))
    (fun x hx _ ↦ h.abs_tailE_le k l hx.2)
    (fun x hx z hz hx1 hz1 ↦ (h.holder k l x z hx.2 hz.2 hx1 hz1).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    (hB.temp · · j) hg0 hax
  exact hc.mono (le_of_eq (by ring))

/-- The axis bound of `E₁₀ ∂₀Δθ`: `∂₀Δθ` vanishes at the foot `(0, x₁)`. -/
private theorem tailE_one_zero_axis (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (h : TailStreamBounds ψ₁ Ψ m A) {C : ℝ} (hν : 2 ≤ ν) (hB : TailBounds P χ ν C) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxν : ν ≤ ‖x‖) :
    |tailE Ψ m 1 0 x * (∂[0] (temperatureTail P χ ν)) x| ≤
      16 * A * C * ν ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ) := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hA := h.nonneg
  have hC0 := hB.nonneg
  have hp1 : 0 < (EuclideanSpace.single 1 (x 1) : ℝ^2) 1 := by
    simp only [Fin.isValue, PiLp.single_eq_same]; exact hx.2
  have hTc := (contDiffAt_tails hP hχ hν0 (show (EuclideanSpace.single 1 (x 1) : ℝ^2) ∈
    upperHalfPlane from hp1)).2
  have hfoot : (∂[0] (temperatureTail P χ ν)) (EuclideanSpace.single 1 (x 1)) = 0 :=
    (isTangentiallyEven_temperatureTail (P := P) (χ := χ) (ν := ν) hP).partialDeriv_zero_eq_zero
      (by simp) hp1.le (hTc.differentiableAt (by norm_num))
  have hb' : ∀ w ∈ upperHalfPlane, PDE.HasPointBounds (∂[0] (temperatureTail P χ ν)) w
      (C * (1 + ‖w‖) ^ (-(2 / 3) : ℝ)) (C * (1 + ‖w‖) ^ ((-(2 / 3) : ℝ) - 1)) :=
    fun w hw ↦ hB.temp' hw 0
  have hg := abs_le_mul_of_foot_of_pointBounds hC0 (by norm_num) (by norm_num) hb' hx
    (by linarith) hfoot
  rw [show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num] at hg
  have hEx := h.abs_tailE_le 1 0 hx.2
  have hx0t : x 0 ≤ 1 + ‖x‖ :=
    (le_abs_self _).trans ((abs_apply_le_norm x 0).trans (by linarith [norm_nonneg x]))
  have hk := mul_rpow_le_sqrt_mul hx.1 hx0t hν1 (by linarith)
  calc |tailE Ψ m 1 0 x * (∂[0] (temperatureTail P χ ν)) x| =
        |tailE Ψ m 1 0 x| * |(∂[0] (temperatureTail P χ ν)) x| := abs_mul _ _
    _ ≤ (2 * A) * (8 * C * x 0 * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) :=
        mul_le_mul hEx hg (abs_nonneg _) (by positivity)
    _ = 16 * A * C * (x 0 * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) := by ring
    _ ≤ 16 * A * C * (x 0 ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2) : ℝ)) := by gcongr
    _ = 16 * A * C * ν ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ) := by ring

/-- The axis bound of `E₀₀ ∂₁Δθ`: `E₀₀ = ∂₀²Ψ` vanishes on the axis and (6.62a) holds at the pair
of `x` and its foot when `x₁ ≥ 1`; otherwise `x₀ ≥ 1`. -/
private theorem tailE_zero_zero_axis (h : TailStreamBounds ψ₁ Ψ m A) {C : ℝ} (hν : 2 ≤ ν)
    (hB : TailBounds P χ ν C) {x : ℝ^2} (hx : x ∈ quadrant) (hxν : ν ≤ ‖x‖) :
    |tailE Ψ m 0 0 x * (∂[1] (temperatureTail P χ ν)) x| ≤
      16 * A * C * ν ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ) := by
  have hν0 : 0 < ν := by linarith
  have hA := h.nonneg
  have hC0 := hB.nonneg
  have hx1 : 1 ≤ ‖x‖ := by linarith
  have ht : ν ≤ 1 + ‖x‖ := by linarith
  have hgx := (hB.temp x hx.2 1).abs_le
  have htν : (1 + ‖x‖) ^ (-(2 / 3) : ℝ) ≤ ν ^ (-(1 / 2) : ℝ) :=
    calc (1 + ‖x‖) ^ (-(2 / 3) : ℝ) ≤ (1 + ‖x‖) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by norm_num)
      _ ≤ ν ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos hν0 ht (by norm_num)
  have hs : 0 ≤ x 0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx.1.le _
  have e : tailE Ψ m 0 0 x = (∂[0] (∂[0] Ψ)) x := by simp [tailE]
  rcases le_or_gt 1 (x 1) with hy1 | hy1
  -- `x₁ ≥ 1`: the foot `q = (0, x₁)` of `x` on the axis has `|q| ≥ 1` and `∂₀²Ψ(q) = 0`
  · set q := x - x 0 • EuclideanSpace.single 0 (1 : ℝ) with hq
    obtain ⟨hq0, hq1, hxq⟩ := foot_apply x
    rw [← hq] at hq0 hq1 hxq
    have hq1' : 0 < q 1 := by rw [hq1]; linarith
    have hqn : 1 ≤ ‖q‖ := by
      have := abs_apply_le_norm q 1; rw [hq1, abs_of_pos (by linarith)] at this; linarith
    -- (6.62a) at the pair of `x` and `q`: `ψ₁(x) |∂₀²Ψ(x)| ≤ A x₀^{1/2}`
    have hH := h.holder 0 0 x q hx.2 hq1' hx1 hqn
    simp only [↓reduceIte, mul_zero, sub_zero, h.axis q hq0 hq1'] at hH
    rw [hxq, abs_of_pos hx.1] at hH
    have hr : 0 < ‖x‖ := by linarith
    -- unweighting with `ψ₁(x)⁻¹ ≤ 5 |x|^{1/6}`; the decay of `∂₁Δθ` absorbs `|x|^{1/6}`
    have hψ0 : ‖x‖ ^ (-(1 / 6) : ℝ) / 5 ≤ holderWeight 0 x := rpow_le_holderWeight_zero x
    have hψpos : 0 < holderWeight 0 x := lt_of_lt_of_le (by positivity) hψ0
    have hinv : (holderWeight 0 x)⁻¹ ≤ 5 * ‖x‖ ^ (1 / 6 : ℝ) := by
      rw [inv_le_comm₀ hψpos (by positivity)]
      calc (5 * ‖x‖ ^ (1 / 6 : ℝ))⁻¹ = ‖x‖ ^ (-(1 / 6) : ℝ) / 5 := by
            rw [Real.rpow_neg hr.le]; field_simp
        _ ≤ holderWeight 0 x := hψ0
    have hE00 : |tailE Ψ m 0 0 x| ≤ 5 * ‖x‖ ^ (1 / 6 : ℝ) * (A * x 0 ^ (1 / 2 : ℝ)) := by
      rw [e]
      calc |(∂[0] (∂[0] Ψ)) x| =
            (holderWeight 0 x)⁻¹ * |holderWeight 0 x * (∂[0] (∂[0] Ψ)) x| := by
            rw [abs_mul, abs_of_pos hψpos]; field_simp
        _ ≤ (5 * ‖x‖ ^ (1 / 6 : ℝ)) * (A * x 0 ^ (1 / 2 : ℝ)) :=
            mul_le_mul hinv hH (abs_nonneg _) (by positivity)
    have hx6 : ‖x‖ ^ (1 / 6 : ℝ) * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) ≤ ν ^ (-(1 / 2) : ℝ) := by
      have h1 : ‖x‖ ^ (1 / 6 : ℝ) ≤ (1 + ‖x‖) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
      have e2 : (1 + ‖x‖) ^ (1 / 6 : ℝ) * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) =
          (1 + ‖x‖) ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      calc ‖x‖ ^ (1 / 6 : ℝ) * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) ≤
            (1 + ‖x‖) ^ (1 / 6 : ℝ) * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) := by gcongr
        _ = (1 + ‖x‖) ^ (-(1 / 2) : ℝ) := e2
        _ ≤ ν ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos hν0 ht (by norm_num)
    have hP0 : 0 ≤ A * C * x 0 ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2) : ℝ) := by positivity
    calc |tailE Ψ m 0 0 x * (∂[1] (temperatureTail P χ ν)) x| =
          |tailE Ψ m 0 0 x| * |(∂[1] (temperatureTail P χ ν)) x| := abs_mul _ _
      _ ≤ (5 * ‖x‖ ^ (1 / 6 : ℝ) * (A * x 0 ^ (1 / 2 : ℝ))) *
            (C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) :=
          mul_le_mul hE00 hgx (abs_nonneg _) (by positivity)
      _ = 5 * A * C * x 0 ^ (1 / 2 : ℝ) *
            (‖x‖ ^ (1 / 6 : ℝ) * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) := by ring
      _ ≤ 5 * A * C * x 0 ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2) : ℝ) := by gcongr
      _ ≤ 16 * A * C * ν ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ) := by linarith
  -- `x₁ < 1`: then `x₀ ≥ 1`, and the bounds `|E₀₀| ≤ 2 A` and `|∂₁Δθ| ≤ C ν^{-1/2}` are enough
  · have hsq := EuclideanSpace.norm_sq_fin_two x
    have hx01 : 1 ≤ x 0 := by nlinarith [hx.1, hx.2]
    have hs1 : 1 ≤ x 0 ^ (1 / 2 : ℝ) := Real.one_le_rpow hx01 (by norm_num)
    have hEx := h.abs_tailE_le 0 0 hx.2
    have hP0 : 0 ≤ A * C * ν ^ (-(1 / 2) : ℝ) := by positivity
    calc |tailE Ψ m 0 0 x * (∂[1] (temperatureTail P χ ν)) x| =
          |tailE Ψ m 0 0 x| * |(∂[1] (temperatureTail P χ ν)) x| := abs_mul _ _
      _ ≤ (2 * A) * (C * ν ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul hEx (hgx.trans (mul_le_mul_of_nonneg_left htν hC0)) (abs_nonneg _)
            (by positivity)
      _ ≤ 16 * A * C * ν ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ) := by nlinarith

/-- The vorticity component of the tails in `X₁`. -/
private theorem isComponentBounded_couplingTail_omega (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (h : TailStreamBounds ψ₁ Ψ m A) {C : ℝ} (hν : 2 ≤ ν) (hB : TailBounds P χ ν C)
    (hcE : |rescaledStrain c φ| ≤ A) :
    IsComponentBounded ν 0 ((couplingTail P χ ν c φ ψ₁).component 0)
      ((24 + 36 * holderGapBound 0) * 17 * (A * C * ν ^ (-(1 / 32) : ℝ))) := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hA := h.nonneg
  have hC0 := hB.nonneg
  have hα : P.farFieldExponent < -(1 / 3) := hP.farFieldExponent_mem.2
  set s := max P.farFieldExponent (-(2 / 3)) with hs
  have hs0 : s ≤ -(1 / 3) := max_le hα.le (by norm_num)
  have e0 : (envelopeExponent 0 : ℝ) = 1 / 7 := by simp [envelopeExponent]
  have hb : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds
      (tailOmega Ψ m (vorticityTail P χ ν) (rescaledStrain c φ)) x
      (17 * A * C * (1 + ‖x‖) ^ s) (17 * A * C * (1 + ‖x‖) ^ (s - 1)) := fun x hx ↦
    (h.isPowBound_tailOmega hcE hx (hB.vort x hx) (hB.vort_deriv x hx)).mono le_rfl
      (le_max_left _ _)
  have hzero : ∀ x : ℝ^2, ‖x‖ < ν →
      tailOmega Ψ m (vorticityTail P χ ν) (rescaledStrain c φ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    intro x hx
    have hz := (vorticityTail_eventuallyEq_zero (P := P) hχ hν0 hx).1
    filter_upwards [hz, partialDeriv_eventuallyEq_zero hz 0,
      partialDeriv_eventuallyEq_zero hz 1] with y h0 h1 h2
    simp only [tailOmega, h0, h1, h2]; ring
  have hω := isComponentBounded_of_pointBounds (i := 0) (by decide) (by positivity)
    (le_max_right _ _) (by rw [e0]; linarith) hν hb hzero
    (fun p hp0 hp1 ↦ h.tailOmega_axis hP hχ hν0 _ hp0 hp1)
  refine (hω.congr fun x hx ↦ (h.couplingTail_omega_eq hx.2).symm).mono ?_
  have hr : ν ^ (s + envelopeExponent 0) ≤ ν ^ (-(1 / 32) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hν1 (by rw [e0]; linarith)
  have hG0 := holderGapBound_nonneg 0
  calc (24 + 36 * holderGapBound 0) * (17 * A * C) * ν ^ (s + envelopeExponent 0) =
        (24 + 36 * holderGapBound 0) * 17 * (A * C * ν ^ (s + envelopeExponent 0)) := by ring
    _ ≤ (24 + 36 * holderGapBound 0) * 17 * (A * C * ν ^ (-(1 / 32) : ℝ)) := by gcongr

/-- The `η` component of the tails in `X₂`. -/
private theorem isComponentBounded_couplingTail_eta (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (h : TailStreamBounds ψ₁ Ψ m A) {C : ℝ} (hν : 2 ≤ ν) (hB : TailBounds P χ ν C)
    (hcE : |rescaledStrain c φ| ≤ A) :
    IsComponentBounded ν 1 ((couplingTail P χ ν c φ ψ₁).component 1)
      ((3000 + 3000 * holderGapBound 1) * (A * C * ν ^ (-(1 / 32) : ℝ))) := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hA := h.nonneg
  have hC0 := hB.nonneg
  have e1 : (envelopeExponent 1 : ℝ) = 1 / 3 + 1 / 100000000 := by
    simp [envelopeExponent, growExponent]
  have hTc : ∀ x ∈ upperHalfPlane, ContDiffAt ℝ 2 (temperatureTail P χ ν) x := fun x hx ↦
    (contDiffAt_tails hP hχ hν0 hx).2.of_le (by norm_num)
  -- the smooth part: point bounds, zero on `|x| < ν` and on the vertical axis
  have hb : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds
      (tailEtaSmooth Ψ m (temperatureTail P χ ν) (rescaledStrain c φ)) x
      (17 * A * C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ))
      (17 * A * C * (1 + ‖x‖) ^ ((-(2 / 3) : ℝ) - 1)) := fun x hx ↦
    h.isPowBound_tailEtaSmooth hcE hx (hB.temp' hx) (hB.temp_deriv x hx)
  have hzero : ∀ x : ℝ^2, ‖x‖ < ν →
      tailEtaSmooth Ψ m (temperatureTail P χ ν) (rescaledStrain c φ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    intro x hx
    have hT := (vorticityTail_eventuallyEq_zero (P := P) hχ hν0 hx).2
    filter_upwards [partialDeriv_eventuallyEq_zero hT 0,
      partialDeriv_eventuallyEq_zero (partialDeriv_eventuallyEq_zero hT 0) 0,
      partialDeriv_eventuallyEq_zero (partialDeriv_eventuallyEq_zero hT 1) 0,
      partialDeriv_eventuallyEq_zero (partialDeriv_eventuallyEq_zero hT 0) 1] with y h0 h1 h2 h3
    simp only [tailEtaSmooth, h0, h1, h2, h3]; ring
  have hsm := isComponentBounded_of_pointBounds (i := 1) (by decide) (by positivity) le_rfl
    (by rw [e1]; norm_num) hν hb hzero
    (fun p hp0 hp1 ↦ h.tailEtaSmooth_axis hP hχ hν0 _ hp0 hp1)
  -- the Hessian terms `E₁₀ ∂₀Δθ` and `E₀₀ ∂₁Δθ`, with their axis bounds
  have h1 := h.isComponentBounded_tailE_mul hχ hν hB 1 0 0 1
    (fun x hx hxν _ ↦ h.tailE_one_zero_axis hP hχ hν hB hx hxν)
  have h2 := h.isComponentBounded_tailE_mul hχ hν hB 0 0 1 1
    (fun x hx hxν _ ↦ h.tailE_zero_zero_axis hν hB hx hxν)
  -- the `η` component is the sum of the three parts on the open upper half-plane
  have hsum := (h1.sub h2).add hsm
  refine (hsum.congr fun x hx ↦ (h.couplingTail_eta_eq hx.2 (hTc x hx.2)).symm).mono ?_
  -- every power of `ν` in the three bounds is at most `ν^{-1/32}`
  have hr : ∀ r : ℝ, r ≤ -(1 / 32) → A * C * ν ^ r ≤ A * C * ν ^ (-(1 / 32) : ℝ) :=
    fun r hr' ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hν1 hr')
      (by positivity)
  have r1 := hr (envelopeExponent 1 - 2 / 3) (by rw [e1]; norm_num)
  have r2 := hr (-(1 / 2)) (by norm_num)
  have r3 := hr (-(1 / 3)) (by norm_num)
  have r4 := hr (-(2 / 3) + envelopeExponent 1) (by rw [e1]; norm_num)
  have hG := holderGapBound_nonneg 1
  have q3 := mul_le_mul_of_nonneg_left r3 hG
  have q4 := mul_le_mul_of_nonneg_left r4 hG
  have hR : 0 ≤ A * C * ν ^ (-(1 / 32) : ℝ) := by positivity
  have hGR : 0 ≤ holderGapBound 1 * (A * C * ν ^ (-(1 / 32) : ℝ)) := mul_nonneg hG hR
  linarith

/-- The `ξ` component of the tails in `X₃` (the modified weights need no axis factor beyond
`ν/2`). -/
private theorem isComponentBounded_couplingTail_xi (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (h : TailStreamBounds ψ₁ Ψ m A) {C : ℝ} (hν : 2 ≤ ν) (hB : TailBounds P χ ν C)
    (hcE : |rescaledStrain c φ| ≤ A) :
    IsComponentBounded ν 2 ((couplingTail P χ ν c φ ψ₁).component 2)
      ((3000 + 3000 * holderGapBound 2) * (A * C * ν ^ (-(1 / 32) : ℝ))) := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hA := h.nonneg
  have hC0 := hB.nonneg
  have e2 : (envelopeExponent 2 : ℝ) = 1 / 3 + 1 / 100000000 := by
    simp [envelopeExponent, growExponent]
  have eg : (growExponent : ℝ) = 1 / 3 + 1 / 100000000 := by norm_num [growExponent]
  have hTc : ∀ x ∈ upperHalfPlane, ContDiffAt ℝ 2 (temperatureTail P χ ν) x := fun x hx ↦
    (contDiffAt_tails hP hχ hν0 hx).2.of_le (by norm_num)
  -- the smooth part: point bounds and zero on `|x| < ν`; `X₃` asks for no axis condition here
  have hb : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds
      (tailXiSmooth Ψ m (temperatureTail P χ ν) (rescaledStrain c φ)) x
      (19 * A * C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ))
      (19 * A * C * (1 + ‖x‖) ^ ((-(2 / 3) : ℝ) - 1)) := fun x hx ↦
    h.isPowBound_tailXiSmooth hcE hx (hB.temp' hx) (hB.temp_deriv x hx)
  have hzero : ∀ x : ℝ^2, ‖x‖ < ν →
      tailXiSmooth Ψ m (temperatureTail P χ ν) (rescaledStrain c φ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    intro x hx
    have hT := (vorticityTail_eventuallyEq_zero (P := P) hχ hν0 hx).2
    filter_upwards [partialDeriv_eventuallyEq_zero hT 1,
      partialDeriv_eventuallyEq_zero (partialDeriv_eventuallyEq_zero hT 0) 1,
      partialDeriv_eventuallyEq_zero (partialDeriv_eventuallyEq_zero hT 1) 1,
      partialDeriv_eventuallyEq_zero (partialDeriv_eventuallyEq_zero hT 1) 0] with y h0 h1 h2 h3
    simp only [tailXiSmooth, h0, h1, h2, h3]; ring
  have hsm := isComponentBounded_two_of_pointBounds (by positivity)
    (by rw [eg]; norm_num) hν hb hzero
  -- the axis hypothesis of the Hessian criterion is empty for `ξ`: `|x| ≥ ν` excludes `|x| < ν/2`
  have hax : ∀ (k l j : Fin 2), ∀ x ∈ quadrant, ν ≤ ‖x‖ → ((2 : Fin 3) ≠ 2 ∨ ‖x‖ < ν / 2) →
      |tailE Ψ m k l x * (∂[j] (temperatureTail P χ ν)) x| ≤
        16 * A * C * ν ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ) := by
    intro k l j x _ hxν hi
    rcases hi with hi | hi
    · exact absurd rfl hi
    · linarith
  -- the Hessian terms `E₁₁ ∂₀Δθ` and `E₀₁ ∂₁Δθ`
  have h1 := h.isComponentBounded_tailE_mul hχ hν hB 1 1 0 2 (hax 1 1 0)
  have h2 := h.isComponentBounded_tailE_mul hχ hν hB 0 1 1 2 (hax 0 1 1)
  -- the `ξ` component is the sum of the three parts on the open upper half-plane
  have hsum := (h1.sub h2).add hsm
  refine (hsum.congr fun x hx ↦ (h.couplingTail_xi_eq hx.2 (hTc x hx.2)).symm).mono ?_
  -- every power of `ν` in the three bounds is at most `ν^{-1/32}`
  have hr : ∀ r : ℝ, r ≤ -(1 / 32) → A * C * ν ^ r ≤ A * C * ν ^ (-(1 / 32) : ℝ) :=
    fun r hr' ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hν1 hr')
      (by positivity)
  have r1 := hr (envelopeExponent 2 - 2 / 3) (by rw [e2]; norm_num)
  have r2 := hr (-(1 / 2)) (by norm_num)
  have r3 := hr (-(1 / 3)) (by norm_num)
  have r4 := hr (-(2 / 3) + growExponent) (by rw [eg]; norm_num)
  have hG := holderGapBound_nonneg 2
  have q3 := mul_le_mul_of_nonneg_left r3 hG
  have q4 := mul_le_mul_of_nonneg_left r4 hG
  have hR : 0 ≤ A * C * ν ^ (-(1 / 32) : ℝ) := by positivity
  have hGR : 0 ≤ holderGapBound 2 * (A * C * ν ^ (-(1 / 32) : ℝ)) := mul_nonneg hG hR
  linarith

end TailStreamBounds

/-- **The tails of the couplings in `Xᵢ` from the bounds of the stream**: for `ν ≥ 2`, a stream
with `TailStreamBounds ψ₁ Ψ m A` and a strain `|c^E| ≤ A`, every component of the tails is
`K A ν^{-1/32}`-bounded in `Xᵢ`, with `K` depending only on the profile and the truncation. The
statement is for a general stream, so that it serves the streams of `ω₁`
(`exists_isComponentBounded_couplingTail`) and the mode stream (`FiniteRankEstimate.lean`).
Proof: the point bounds of the truncation tails are uniform in `ν ≥ 1`
(`exists_hasPointBounds_tails`). The vorticity component and the parts of the `η` and `ξ`
components without the Hessian of `Ψ` have point bounds and are bounded by
`isComponentBounded_of_pointBounds` and `isComponentBounded_two_of_pointBounds`; the Hessian
terms are bounded by `isComponentBounded_hessian_mul_tail`. -/
theorem exists_isComponentBounded_couplingTail_of_bounds (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν c A m : ℝ⦄ ⦃φ ψ₁ Ψ : ℝ^2 → ℝ⦄, 2 ≤ ν → TailStreamBounds ψ₁ Ψ m A →
      |rescaledStrain c φ| ≤ A → ∀ i,
        IsComponentBounded ν i ((couplingTail P χ ν c φ ψ₁).component i)
          (K * A * ν ^ (-(1 / 32) : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_tailBounds hP hχ
  have hG0 := holderGapBound_nonneg 0
  have hG1 := holderGapBound_nonneg 1
  have hG2 := holderGapBound_nonneg 2
  set Gm := holderGapBound 0 + holderGapBound 1 + holderGapBound 2 with hGm
  refine ⟨3000 * (1 + Gm) * |C|, by positivity, fun ν c A m φ ψ₁ Ψ hν h hcE i ↦ ?_⟩
  have hB := hC ν (by linarith)
  have hC0 := hB.nonneg
  have hA := h.nonneg
  have hR : 0 ≤ A * C * ν ^ (-(1 / 32) : ℝ) := by positivity
  have eK : 3000 * (1 + Gm) * |C| * A * ν ^ (-(1 / 32) : ℝ) =
      3000 * (1 + Gm) * (A * C * ν ^ (-(1 / 32) : ℝ)) := by rw [abs_of_nonneg hC0]; ring
  rw [eK]
  fin_cases i
  · refine (h.isComponentBounded_couplingTail_omega hP hχ hν hB hcE).mono ?_
    nlinarith [mul_nonneg hG1 hR, mul_nonneg hG2 hR, mul_nonneg hG0 hR]
  · refine (h.isComponentBounded_couplingTail_eta hP hχ hν hB hcE).mono ?_
    nlinarith [mul_nonneg hG1 hR, mul_nonneg hG2 hR, mul_nonneg hG0 hR]
  · refine (h.isComponentBounded_couplingTail_xi hP hχ hν hB hcE).mono ?_
    nlinarith [mul_nonneg hG1 hR, mul_nonneg hG2 hR, mul_nonneg hG0 hR]

variable {D : FiniteRankData} {B : Budgets D}

/-- **The tails of the coupling comparison** (Part I, Section 6.4.9): from `P.Spec` and the
certificate bundle, for `γ ≤ 1/32`, there are `K` and `ν₁` such that at every comparison time of a
bootstrap history with `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and for every half-plane stream `ψ₁` of `ω₁`, every
component of `couplingTail` is `K (δ + ν^{-γ})`-bounded in `Xᵢ`. It is one of the four terms of
the coupling difference in `exists_couplingComparison`. Proof: `exists_tailStreamBounds` bounds
the stream and the 3D strain with a fixed constant,
`exists_isComponentBounded_couplingTail_of_bounds` gives the bound `K ν^{-1/32}`, and
`ν^{-1/32} ≤ ν^{-γ} ≤ δ + ν^{-γ}`. If `χ` is not a truncation cutoff, there is no comparison
time. -/
theorem exists_isComponentBounded_couplingTail (hP : P.Spec) (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        ∀ i, IsComponentBounded ν i
          ((couplingTail P χ ν (S.scale t) (S.remainderStream t) ψ₁).component i)
          (K * (δ + ν ^ (-γ))) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, one_pos, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨Kt, hKt, hdet⟩ := exists_isComponentBounded_couplingTail_of_bounds hP hχ
  obtain ⟨Ks, νs, hKs, hνs, hst⟩ := exists_tailStreamBounds (χ := χ) (ν₂ := ν₂) hP C
  refine ⟨Kt * Ks, max νs 2, by positivity, lt_max_of_lt_right two_pos,
    fun ν hν δ hδ S t ht ψ₁ hψ i ↦ ?_⟩
  have hν2 : 2 ≤ ν := (le_max_right _ _).trans hν
  have hνs' : νs ≤ ν := (le_max_left _ _).trans hν
  have hν1 : 1 ≤ ν := by linarith
  have hδs : δ ≤ νs⁻¹ := hδ.trans (inv_anti₀ hνs (le_max_left _ _))
  obtain ⟨hcE, hstr⟩ := hst ν hνs' δ hδs S t ht
  obtain ⟨Ψ, m, hT⟩ := hstr ψ₁ hψ
  have hδ0 : 0 < δ := ht.history.toIsSupportedHistory.delta_pos
  refine (hdet hν2 hT hcE i).mono ?_
  have hr : ν ^ (-(1 / 32) : ℝ) ≤ ν ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  have hp : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg (by linarith) _
  calc Kt * Ks * ν ^ (-(1 / 32) : ℝ) ≤ Kt * Ks * ν ^ (-γ) := by gcongr
    _ ≤ Kt * Ks * (δ + ν ^ (-γ)) := by gcongr; linarith

end Euler.BoundaryBlowup
