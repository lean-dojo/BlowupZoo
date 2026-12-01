/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocityWeighted
public import EulerBlowup.Boundary.Velocity.RescaledVelocityRemainder
public import EulerBlowup.Boundary.Velocity.MainTermsWeighted

/-!
# The 3D velocity estimates in terms of the vorticity (Part I, (6.43), (6.61b), (6.62b), (6.62c))

## Motivation

The other modules of this folder estimate the 3D velocity through the main source `Ω(f)` of
(6.40). What do these estimates say in terms of the vorticity `ω = f` itself, which is the
quantity that the energy controls? (step 2 of the Euler outline, the elliptic estimates; question
`bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.3.4, estimate the 3D velocity `u(f)` of the rescaled stream
function whose vorticity is `ω = f`. The estimates of the modules `RescaledVelocity*.lean` are
stated for the main source `Ω(f)` of (6.40); here they are combined with the source transfer
(6.42) (`exists_isSource_mainSource`, `exists_sourceNorm_weight_mainSource_sub_le`,
`exists_abs_mainSource_sub_holder_le`) into statements about `ω` itself. Thresholds `ν` and
constants are chosen before `c, S, M, ω, φ`; all estimates hold on the open upper half-plane
inside `|x| < R₄`, `R₄ = cutoffRadius c 4`, which contains the support disc `|x| ≤ S` under the
smallness `C_l (1 + S) < ν`.

The statements differ from the printed ones in three points. The weighted form of (6.61b) keeps
the term `‖|x|⁻¹ f‖_∞`, which (6.42) carries and (6.61a), (6.61b) drop: the source transfer is
proved with it (for `X₁` data it is at most `‖f‖_{X₁}`, so the `X₁` forms have the printed
right-hand side). The quotients `u/x₀`, `v/x₁` are stated as the multiplied bounds
`|u| ≤ C M |x₀| ⟨x⟩^{-1/32}`, `|v| ≤ C M x₁ ⟨x⟩^{-1/32}`. (6.62c) holds in the weighted class:
its lower-order terms need only the decay of the main stream, which the weighted norm
`‖|x|²/⟨x⟩² Ω(f)‖_{X₁}` gives (`exists_velocityHolder_constants_of_mul` in
`RescaledVelocityHolder.lean`), and its top order needs the Hölder constant of `Ω(f)` on the
closed half-plane, which (6.42) transfers from `f`.

## Main results

Each statement gives a threshold `ν < 1/32` and a constant `C` for **all** scales, sizes,
vorticities and streams with `IsSupportedRescaledStream c S ω φ` and `C_l (1 + S) < ν`.

* `exists_mainSource_chain`: the chain (6.43) for `X₁` data,
  `|φ_xy(0)| ≲ ‖ω‖_{X₁}`, `Ψ_xy(0) = φ_xy(0)`, `‖Ω(f)‖_{X₁} ≲ ‖ω‖_{X₁}`,
  `‖Ω(f) - ω‖_{X₁} ≲ C_l S ‖ω‖_{X₁}`.
* `exists_abs_rescaledVelocity_le_of_weight` and `exists_abs_rescaledVelocity_le_of_sourceNorm`:
  (6.61b), `|∇u| + |u/x₀| + |v/x₁| ≲ ⟨x⟩^{-1/32} M`, in the weighted form with
  `M = ‖|x|²/⟨x⟩² f‖_{X₁} + ‖|x|⁻¹ f‖_∞` and in the `X₁` form.
* `exists_abs_weighted_rescaledVelocity_sub_le_of_sourceNorm`: (6.62b) for `1 ≤ |x|, |z| < R₄`,
  for `∇u` and for `∇ũ`, `ũ = (u - u_x(0) x, v + u_x(0) y)`.
* `exists_rescaledVelocity_holder_of_mul`: (6.62c) in the weighted class, the `C^{1/2}` norm of
  `∇u`: its supremum is bounded by `C M` and its `1/2`-Hölder seminorm by `C (L + M)`, `L` the
  Hölder constant of `ω` on the closed half-plane and `M` the weighted bound (with
  `‖|x|⁻¹ ω‖_∞`).
* `IsSupportedRescaledStream.isSource`, `IsSupportedRescaledStream.scale_le_one`,
  `IsSource.abs_le_mul_norm`, `IsSource.mono`: a vorticity with `‖ω‖_{X₁} ≤ M` is an `X₁` source,
  the smallness gives `C_l ≤ 1`, an `X₁` source has `|ω(y)| ≤ M |y|`, and a larger bound keeps
  the class.

## Relations

The source transfer (6.42) is `exists_isSource_mainSource` (`MainTermsNorm.lean`) and
`exists_sourceNorm_weight_mainSource_sub_le`, `exists_abs_mainSource_sub_holder_le`
(`MainTermsWeighted.lean`); the bound of `φ_xy(0)` is `exists_abs_mixedDeriv_le`
(`MainTerms.lean`). The estimates in terms of the main source are
`exists_abs_rescaledVelocity_le_of_mul`, `exists_abs_rescaledVelocity_le_of_source`
(`RescaledVelocityBounds.lean`), `exists_abs_weighted_rescaledVelocity_sub_le`
(`RescaledVelocityWeighted.lean`) and `exists_abs_rescaledVelocity_sub_le_of_holder_of_mul`
(`RescaledVelocityHolder.lean`); each result of this module is one of them after the transfer.

`Stability/FarCouplingComparison.lean` uses the four velocity estimates and
`Stability/FarFieldBounds.lean` the weighted form of (6.61b). `RescaledVelocityComparison.lean`
and `RescaledVelocityHolderComparison.lean` use the chain `exists_mainSource_chain`.

## What stays open

Nothing in this module. The thresholds and the constants are not computed. The bound
`|ω(y)| ≤ M |y|` is a hypothesis of the weighted forms. (6.62b) is stated for points with
`1 ≤ |x|, |z| < R₄`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.40)-(6.43), (6.61), (6.62).
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq.BoundaryBlowup
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-! ### Preliminaries -/

/-- `min(|y|^{29/10}, |y|^{-1/16}) ≤ |y|`. -/
theorem min_rpow_le_norm (y : ℝ^2) :
    min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) ≤ ‖y‖ := by
  rcases le_total ‖y‖ 1 with h1 | h1
  · refine (min_le_left _ _).trans ?_
    have := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg y) h1 (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 29 / 10)
    rwa [Real.rpow_one] at this
  · refine (min_le_right _ _).trans ?_
    exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)).trans h1

/-- An `X₁` source grows at most linearly: `|ω(y)| ≤ M |y|` on the closed upper half-plane. -/
theorem IsSource.abs_le_mul_norm {ω : ℝ^2 → ℝ} {M : ℝ} (h : IsSource ω M) {y : ℝ^2}
    (hy : 0 ≤ y 1) : |ω y| ≤ M * ‖y‖ :=
  (h.abs_le_min hy).trans (mul_le_mul_of_nonneg_left (min_rpow_le_norm y) h.nonneg)

/-- A larger bound keeps an `X₁` source. -/
theorem IsSource.mono {ω : ℝ^2 → ℝ} {M M' : ℝ} (h : IsSource ω M) (hMM' : M ≤ M') :
    IsSource ω M' :=
  ⟨h.nonneg.trans hMM', h.continuousOn, h.odd,
    h.norm_le.trans (ENNReal.ofReal_le_ofReal hMM')⟩

variable {c S : ℝ} {ω φ : ℝ^2 → ℝ}

/-- Under the hypotheses of Section 6.2, a vorticity with `‖ω‖_{X₁} ≤ M` is an `X₁` source. -/
theorem IsSupportedRescaledStream.isSource (hS : IsSupportedRescaledStream c S ω φ) {M : ℝ}
    (hM : 0 ≤ M) (h : sourceNorm ω ≤ ENNReal.ofReal M) : IsSource ω M :=
  ⟨hM, hS.continuous.continuousOn, hS.odd, h⟩

/-- Smallness of `C_l (1 + S)` below `1/32` gives `C_l ≤ 1`. -/
theorem IsSupportedRescaledStream.scale_le_one (hS : IsSupportedRescaledStream c S ω φ) {ν : ℝ}
    (hν : ν < 1 / 32) (hcS : c * (1 + S) < ν) : c ≤ 1 := by
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  nlinarith

/-- The weighted sup bound of `Ω† = ω r^{3/2}` of an `X₁` vorticity, the input of
Propositions 6.7 and 6.9. -/
private theorem abs_weightedVorticity_mul_le (hS : IsSupportedRescaledStream c S ω φ) {M : ℝ}
    (hω : IsSource ω M) {y : ℝ^2} (hy : 0 < y 1) :
    |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ 2 * M := by
  have hM0 := hω.nonneg
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hy
  have hd : |ω y| ≤ M * ‖y‖ ^ (-(1 / 16) : ℝ) :=
    (hω.abs_le_min hy.le).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
  have e1 : ‖y‖ ^ (-(1 / 16) : ℝ) * ‖y‖ ^ (1 / 16 : ℝ) = 1 := by
    rw [← Real.rpow_add hy0]; norm_num
  have e2 : ‖y‖ * ‖y‖ ^ (-1 : ℝ) = 1 := by
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hy0.ne']
  have hwy : |radius c y * integratingFactor c y| ≤ 1 :=
    abs_radius_mul_integratingFactor_le_one hS.scale_pos.le hy.le
  have hpos1 : 0 ≤ ‖y‖ ^ (-1 : ℝ) := by positivity
  have hpos2 : 0 ≤ ‖y‖ ^ (1 / 16 : ℝ) := by positivity
  have ha : |ω y| * ‖y‖ ^ (-1 : ℝ) ≤ M := by
    calc |ω y| * ‖y‖ ^ (-1 : ℝ) ≤ M * ‖y‖ * ‖y‖ ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right (hω.abs_le_mul_norm hy.le) hpos1
      _ = M := by rw [mul_assoc, e2, mul_one]
  have hb : |ω y| * ‖y‖ ^ (1 / 16 : ℝ) ≤ M := by
    calc |ω y| * ‖y‖ ^ (1 / 16 : ℝ) ≤ M * ‖y‖ ^ (-(1 / 16) : ℝ) * ‖y‖ ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hd hpos2
      _ = M := by rw [mul_assoc, e1, mul_one]
  change |ω y * (radius c y * integratingFactor c y)| * _ ≤ _
  rw [abs_mul]
  calc |ω y| * |radius c y * integratingFactor c y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ))
      ≤ |ω y| * 1 * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) := by gcongr
    _ ≤ 2 * M := by linarith

/-! ### The chain (6.43) -/

/-- **The chain (6.43) for `X₁` data.** For `C_l (1 + S) < ν` and `‖ω‖_{X₁} ≤ M`:
`|φ_xy(0)| ≤ C M`, `Ψ_xy(0) = φ_xy(0)` for the main stream `Ψ` of (6.40), the main source `Ω(f)` of
(6.40) is an `X₁` source with `‖Ω(f)‖_{X₁} ≤ C M`, and `‖Ω(f) - ω‖_{X₁} ≤ C C_l S M` ((6.42)).

This is the entry to every estimate in terms of `‖ω‖_{X₁}`: it turns a bound of the vorticity
into a bound of the main source and of the coefficient of the correction. Proof:
`exists_isSource_mainSource` for the last two items, with `|ω(y)| ≤ M |y|` for `X₁` data, and
`exists_abs_mixedDeriv_le` for the first two. -/
theorem exists_mainSource_chain :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        0 ≤ M → sourceNorm ω ≤ ENNReal.ofReal M →
        |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ C * M ∧
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (mainStream c φ))) 0 =
            (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 ∧
          IsSource (mainSource c ω φ) (C * M) ∧
          sourceNorm (fun x ↦ mainSource c ω φ x - ω x) ≤ ENNReal.ofReal (C * c * S * M) := by
  obtain ⟨ν₁, C₁, hν₁, hν₁32, hC₁, hsrc⟩ := exists_isSource_mainSource
  obtain ⟨ν₂, C₂, hν₂, -, hC₂, hmix⟩ :=
    exists_abs_mixedDeriv_le (α := 1) (β := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨min ν₁ ν₂, C₁ + 2 * C₂, lt_min hν₁ hν₂, (min_le_left _ _).trans_lt hν₁32,
    by positivity, fun c S M ω φ hS hcS hM0 hω ↦ ?_⟩
  have hc := hS.scale_pos
  have hS0 : 0 ≤ S := by linarith [hS.one_le]
  have hω' := hS.isSource hM0 hω
  obtain ⟨hΩ, hdiff⟩ := hsrc hS (hcS.trans_le (min_le_left _ _)) hω
    fun y hy ↦ hω'.abs_le_mul_norm hy.le
  obtain ⟨hφ, heq⟩ := hmix hS (hcS.trans_le (min_le_right _ _)) (M := 2 * M) fun y hy ↦ by
    simpa using abs_weightedVorticity_mul_le hS hω' hy
  refine ⟨hφ.trans (by nlinarith), heq, hΩ.mono (by nlinarith), hdiff.trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ c * S * M := by positivity
  nlinarith

/-! ### (6.61b) -/

/-- **(6.61b), weighted form.** For `C_l (1 + S) < ν`, `‖|x|²/⟨x⟩² ω‖_{X₁} ≤ M` and
`|ω(y)| ≤ M |y|` (the term `‖|x|⁻¹ f‖_∞` of (6.42)), the 3D velocity `u = rescaledVelocity c φ`
satisfies, on the open half-plane inside `|x| < R₄`, `|∂ₖu_j(x)| ≤ C M ⟨x⟩^{-1/32}`,
`|u₀(x)| ≤ C M |x₀| ⟨x⟩^{-1/32}` and `|u₁(x)| ≤ C M x₁ ⟨x⟩^{-1/32}`. -/
theorem exists_abs_rescaledVelocity_le_of_weight :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        0 ≤ M → sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
        (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
        ∀ x : ℝ^2, 0 < x 1 → ‖x‖ < cutoffRadius c 4 →
          (∀ k j : Fin 2, |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x| ≤
              C * M * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
            |rescaledVelocity c φ x 0| ≤ C * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
            |rescaledVelocity c φ x 1| ≤ C * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨ν, C₁, hν, hν32, hC₁, hJ⟩ := exists_sourceNorm_weight_mainSource_sub_le
  obtain ⟨C₂, hC₂, hV⟩ := exists_abs_rescaledVelocity_le_of_mul
  refine ⟨ν, C₂ * C₁, hν, hν32, by positivity, fun c S M ω φ hS hcS hM0 hω hlin ↦ ?_⟩
  have h := hV hS (hS.scale_le_one hν32 hcS) (by positivity) (hJ hS hcS hω hlin).2
  intro x hx hxR
  obtain ⟨h1, h2, h3⟩ := h x hx hxR
  refine ⟨fun k j ↦ (h1 k j).trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring)),
    h3.trans (le_of_eq (by ring))⟩

/-- **(6.61b), `X₁` form.** For `C_l (1 + S) < ν` and `‖ω‖_{X₁} ≤ M`, the bounds of
`exists_abs_rescaledVelocity_le_of_weight` hold with `C M`; this is the printed right-hand side
(for `X₁` data `‖|x|⁻¹ ω‖_∞ ≤ ‖ω‖_{X₁}`). -/
theorem exists_abs_rescaledVelocity_le_of_sourceNorm :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        0 ≤ M → sourceNorm ω ≤ ENNReal.ofReal M →
        ∀ x : ℝ^2, 0 < x 1 → ‖x‖ < cutoffRadius c 4 →
          (∀ k j : Fin 2, |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x| ≤
              C * M * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
            |rescaledVelocity c φ x 0| ≤ C * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
            |rescaledVelocity c φ x 1| ≤ C * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨ν, C₁, hν, hν32, hC₁, hchain⟩ := exists_mainSource_chain
  obtain ⟨C₂, hC₂, hV⟩ := exists_abs_rescaledVelocity_le_of_source
  refine ⟨ν, C₂ * C₁, hν, hν32, by positivity, fun c S M ω φ hS hcS hM0 hω ↦ ?_⟩
  have h := hV hS (hS.scale_le_one hν32 hcS) (hchain hS hcS hM0 hω).2.2.1
  intro x hx hxR
  obtain ⟨h1, h2, h3⟩ := h x hx hxR
  refine ⟨fun k j ↦ (h1 k j).trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring)),
    h3.trans (le_of_eq (by ring))⟩

/-! ### (6.62b) -/

/-- **(6.62b) for `X₁` data.** For `C_l (1 + S) < ν`, `‖ω‖_{X₁} ≤ M` and `x, z` in the open
half-plane with `1 ≤ |x|, |z| < R₄` (this contains Part I's range `ν/4 ≤ |x|, |z| ≤ S`, `ν > 4`):
`|ψ₁(x) ∂ₖu_j(x) - ψ₁(z) ∂ₖu_j(z)| ≤ C M |x - z|^{1/2}`, and the same for `∇ũ`, whose entries are
`∂ₖu_j - s_{jk} u_x(0)` with `u_x(0) = ∂₀u₀(0)` and the signs `strainSign`. -/
theorem exists_abs_weighted_rescaledVelocity_sub_le_of_sourceNorm :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        0 ≤ M → sourceNorm ω ≤ ENNReal.ofReal M →
        ∀ x z : ℝ^2, 0 < x 1 → 1 ≤ ‖x‖ → ‖x‖ < cutoffRadius c 4 → 0 < z 1 → 1 ≤ ‖z‖ →
          ‖z‖ < cutoffRadius c 4 → ∀ k j : Fin 2,
            |holderWeight 0 x * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
                holderWeight 0 z * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) z| ≤
              C * M * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
            |holderWeight 0 x * ((∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
                  strainSign j k * (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c φ y 0)) 0) -
                holderWeight 0 z * ((∂[k] (fun y ↦ rescaledVelocity c φ y j)) z -
                  strainSign j k * (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c φ y 0)) 0)| ≤
              C * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨ν, C₁, hν, hν32, hC₁, hchain⟩ := exists_mainSource_chain
  obtain ⟨C₂, hC₂, hV⟩ := exists_abs_weighted_rescaledVelocity_sub_le
  refine ⟨ν, C₂ * C₁, hν, hν32, by positivity, fun c S M ω φ hS hcS hM0 hω ↦ ?_⟩
  have h := hV hS (hS.scale_le_one hν32 hcS) (hchain hS hcS hM0 hω).2.2.1
  intro x z hx hx1 hxR hz hz1 hzR k j
  obtain ⟨h1, h2⟩ := h x z hx hx1 hxR hz hz1 hzR k j
  exact ⟨h1.trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring))⟩

/-! ### (6.62c) -/

/-- **(6.62c) for the weighted class, the full `C^{1/2}` norm.** For `C_l (1 + S) < ν`,
`‖w₂ ω‖_{X₁} ≤ M`, `w₂ = |x|²/(1 + |x|²)`, `|ω(y)| ≤ M |y|` on the open upper half-plane and
`|ω(y) - ω(z)| ≤ L |y - z|^{1/2}` on the closed upper half-plane, the 3D velocity gradient is
bounded by `C M` and `1/2`-Hölder with constant `C (L + M)` on the open half-plane inside
`|x| < R₄`. This is the estimate of Part I, Section 6.3.4 (the regular form of (6.62c)) for sources
that may have a quadratic jet at the origin and need not lie in `X₁`, such as the truncated profile
and the finite-rank part: the main source is in the weighted class and Hölder by (6.42). Proof:
the supremum is the weighted form of (6.61b); the Hölder bound is
`exists_abs_rescaledVelocity_sub_le_of_holder_of_mul` applied to the main source, whose weighted
norm and Hölder constant are bounded by the two forms of (6.42). -/
theorem exists_rescaledVelocity_holder_of_mul :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M L : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ →
        c * (1 + S) < ν → sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
        (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
        (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |ω y - ω z| ≤ L * ‖y - z‖ ^ (1 / 2 : ℝ)) →
        ∀ k j : Fin 2,
          (∀ x : ℝ^2, 0 < x 1 → ‖x‖ < cutoffRadius c 4 →
            |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x| ≤ C * M) ∧
          ∀ x z : ℝ^2, 0 < x 1 → ‖x‖ < cutoffRadius c 4 → 0 < z 1 → ‖z‖ < cutoffRadius c 4 →
            |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
                (∂[k] (fun y ↦ rescaledVelocity c φ y j)) z| ≤
              C * (L + M) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨ν₁, C₁, hν₁, hν₁32, hC₁, hJ⟩ := exists_sourceNorm_weight_mainSource_sub_le
  obtain ⟨ν₂, C₂, hν₂, -, hC₂, hJ2⟩ :=
    exists_abs_mainSource_sub_holder_le (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ν₃, C₃, hν₃, -, hC₃, hsup⟩ := exists_abs_rescaledVelocity_le_of_weight
  obtain ⟨C₄, hC₄, hV⟩ := exists_abs_rescaledVelocity_sub_le_of_holder_of_mul
  set ν := min ν₁ (min ν₂ ν₃)
  have hν : 0 < ν := lt_min hν₁ (lt_min hν₂ hν₃)
  refine ⟨ν, C₃ + C₄ * (C₂ + C₁), hν, (min_le_left _ _).trans_lt hν₁32,
    by positivity, fun c S M L ω φ hS hcS hω hlin hL k j ↦ ?_⟩
  have hcS₁ : c * (1 + S) < ν₁ := hcS.trans_le (min_le_left _ _)
  have hcS₂ : c * (1 + S) < ν₂ := hcS.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcS₃ : c * (1 + S) < ν₃ := hcS.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hM0 : 0 ≤ M := by
    have h := hlin (EuclideanSpace.single 1 1) (by simp)
    rw [PiLp.norm_single, norm_one, mul_one] at h
    exact (abs_nonneg _).trans h
  have hL0 : 0 ≤ L := by
    have h := hL (EuclideanSpace.single 1 1) 0 (by simp) (by simp)
    rw [sub_zero, PiLp.norm_single, norm_one, Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  obtain ⟨-, -, hhol⟩ := hJ2 hS hcS₂ hω hlin hL
  have hΩ := (hJ hS hcS₁ hω hlin).2
  refine ⟨fun x hx hxR ↦ ?_, fun x z hx hxR hz hzR ↦ ?_⟩
  · have h := (hsup hS hcS₃ hM0 hω hlin x hx hxR).1 k j
    have h1 : (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
    have hCM : 0 ≤ C₃ * M := by positivity
    calc |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x| ≤ C₃ * M * 1 :=
          h.trans (mul_le_mul_of_nonneg_left h1 hCM)
      _ ≤ (C₃ + C₄ * (C₂ + C₁)) * M := by
          have : 0 ≤ C₄ * (C₂ + C₁) * M := by positivity
          nlinarith
  · have h := hV hS (hS.scale_le_one hν₁32 hcS₁) (by positivity) hΩ hhol x z hx hxR hz hzR k j
    have hpow : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hpow)
    have : C₄ * (C₂ * (L + M) + C₁ * M) ≤ C₄ * ((C₂ + C₁) * (L + M)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC₄
      nlinarith
    nlinarith

end Euler.BoundaryBlowup
