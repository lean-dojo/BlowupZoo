/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.SourceHolder
public import EulerBlowup.Boundary.Velocity.Origin
public import PDE.Fluid.Incompressible.HalfPlane.DecayingQuotients
public import BoussinesqBlowup.Boundary.Interfaces.Velocity
import PDE.Fluid.Incompressible.HalfPlane.VelocityHigherOrder
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The Hessian of the stream function of an `X₁` source (Part I, Lemma 6.11, (6.59)-(6.61))

## Motivation

The 3D velocity near the wall is compared with the planar velocity of a source in the class
`X₁`. What does the Hessian of the planar stream function of such a source look like at the
origin and at infinity, with constants proportional to the norm of the source? (step 2 of the
Euler outline, the elliptic estimates, Part I, Lemma 6.11; question `bb-steps`)

## The idea

For an `X₁` source `Ω` (`IsSource Ω M`: continuous on the closed upper half-plane, odd in `x₀`,
`‖Ω‖_{X₁} ≤ M`, Part I (6.33)), the stream function is the grouped quadrant potential
`Ψ = quadrantPotential Ω`, the canonical solution of `-ΔΨ = Ω` that vanishes on the boundary, is
odd in `x₀` and grows slower than `|x|²`. The bare equation `-ΔΨ = Ω` does not fix `Ψ` (adding
`x₀ x₁` changes the coefficients); the version of 9 December 2026 gives `Ψ` in the lemma by the
Green formula (6.20), and the grouped potential is that formula with the four images of the odd
extension in one integrand, which converges for every `X₁` source. Write
`c = mixedCoefficient Ω = (4/π) ∫_Q K₁ Ω` and `d = quarticCoefficient Ω`. The estimates are the
general weighted Hessian estimates of PDEAtlas for a source with a power bound and a local
Hölder bound, applied with the exponents that the `X₁` norm gives.

The coefficient `d` is the integral formula of Part I (4.26) for `∂₁₁₁₂Ψ(0)`: for `C^{1/2}` data
the stream function is only `C^{2,1/2}` and `d` is the coefficient of its fourth-order expansion,
not a classical fourth derivative.

## Main results

* `exists_hessian_expansion` (Lemma 6.11, (6.57)):
  `|∂ₗ∂ₖΨ(x) - (c mₖₗ + d ∂ₖ∂ₗG(x))| ≤ C M |x|^{5/2}` for `|x| ≤ 1`, and
  `|∂ₗ∂ₖΨ(x) - c mₖₗ| ≤ C M min(|x|², 1)` on the open upper half-plane, with
  `mₖₗ = 1 - δₖₗ` and `G = (x₀³x₁ - x₀x₁³)/6` (all `X₁` sources; `C` is not computed).
* `abs_coefficients_le` (Lemma 6.11): `|c| ≤ 66 M` and `|d| ≤ 77 M` from the growing-weight sup
  `‖Ω φ_{g,1}‖_∞ ≤ M` alone (all continuous odd sources).
* `IsSource.mixedDerivAtOrigin_quadrantPotential`: `c` is `Ψ_xy(0)` as the interior limit of the
  Boussinesq interfaces, and `c_ω(Ω) = -c` (all `X₁` sources).
* `exists_decay_of_source` and `exists_decay_of_mul` ((6.59a), (6.59b), the two-dimensional part
  of (6.61a)): `|∇²Ψ(x)|`, `|∂₁Ψ(x)|/|x₀|`, `|∂₀Ψ(x)|/x₁` and `|Ψ(x)|/(|x₀| x₁)` are at most
  `C M ⟨x⟩^{-1/32}`, for `X₁` sources and for sources with `‖|x|²/⟨x⟩² f‖_{X₁} ≤ M`. The printed
  (6.61a) applies (6.59) with `p = 0`; the `X₁` norm only bounds the global Hölder seminorm of
  `⟨x⟩^{-1/6} Ω`, so `p = 1/6` is used.
* `exists_abs_hessian_sub_le_of_holder_of_mul` ((6.60), Hölder part): for a source of the
  weighted class of (6.61a) that is also globally `1/2`-Hölder with constant `L`,
  `[∇²Ψ]_{C^{1/2}} ≤ C L`. An `X₁` source alone is only locally Hölder with constant growing
  like `|x|^{1/6}`.
* `IsSource.isHalfPlaneStream` and `isHalfPlaneStream_quadrantPotential_of_mul`: the grouped
  quadrant potential is the half-plane stream function of the source, for `X₁` sources and for
  the weighted class of (6.61a).
* `exists_weighted_hypotheses`: the power bound and the local Hölder bound of an `X₁` source,
  with one constant.

## Relations

The class `IsSource` and its Hölder bounds are in `SourceBounds.lean` and `SourceHolder.lean`;
the coefficients at the origin in `Origin.lean`; the general estimates
(`IncompressibleFlow.exists_abs_hessian_sub_expansion_le` and its companions) are of PDEAtlas.
The results are used by more than twenty modules: the expansions and comparisons of the 3D
velocity in this folder (`RescaledVelocityExpansion.lean`, `RescaledVelocityComparison.lean`,
`RescaledVelocityHolder.lean`) and the comparisons of
`Stability/` (`Stability/CouplingSourceVelocity.lean`, `Stability/FarXiVelocity.lean`,
`Stability/InnerComparisons.lean`, `Stability/VelocityDifference.lean`).

## What stays open

Nothing in this module. The constants `C` exist and are not computed; the two coefficients have
the bounds `66 M` and `77 M`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Lemma 6.11, (4.26), (6.33),
  (6.57), (6.59)-(6.61), App. C.3.3.
-/

@[expose] public noncomputable section

open Set Filter GreenFunction IncompressibleFlow Boussinesq.BoundaryBlowup
open scoped Topology ENNReal

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### `C²` regularity up to the boundary -/

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {Ω : ℝ^2 → ℝ} {M : ℝ}

/-! ### The hypotheses of the general estimates -/

/-- **The weighted hypotheses of an `X₁` source.** There is `C ≥ 1` such that every `X₁` source
`Ω` with `‖Ω‖_{X₁} ≤ M` satisfies `|Ω(y)| ≤ C M min(|y|^{29/10}, |y|^{-1/16})` and the local Hölder
bound `|Ω(y) - Ω(z)| ≤ C M min(|x|², |x|^{1/6}) |y - z|^{1/2}` on `B(x, |x|/2)`, with one common
constant: the hypotheses of the general weighted Hessian estimates with `a = 29/10`,
`b = 1/16`, `γ = 2`, `ε = 1/6` and `α = 1/2`. -/
theorem exists_weighted_hypotheses : ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M →
    (∀ y : ℝ^2, 0 ≤ y 1 →
      |Ω y| ≤ C * M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ))) ∧
    ∀ x : ℝ^2, x ≠ 0 → ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖x - y‖ ≤ ‖x‖ / 2 →
      ‖x - z‖ ≤ ‖x‖ / 2 →
        |Ω y - Ω z| ≤ C * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hX⟩ := exists_abs_sub_le
  refine ⟨C₀ + 1, by linarith, fun Ω M h ↦ ⟨fun y hy ↦ ?_, fun x hx y z hy hz hxy hxz ↦ ?_⟩⟩
  · have hM := h.nonneg
    have hm : 0 ≤ min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) :=
      le_min (by positivity) (by positivity)
    calc |Ω y| ≤ M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) := h.abs_le_min hy
      _ ≤ (C₀ + 1) * M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) := by
          have : M ≤ (C₀ + 1) * M := by nlinarith
          exact mul_le_mul_of_nonneg_right this hm
  · have hM := h.nonneg
    have hm : 0 ≤ min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) := le_min (by positivity) (by positivity)
    refine (hX h x hx y z hy hz hxy hxz).trans ?_
    have : C₀ * M ≤ (C₀ + 1) * M := by nlinarith
    gcongr

/-! ### Lemma 6.11 -/

/-- **Part I, Lemma 6.11, (6.57).** There is `C` such that for every `X₁` source `Ω` with
`‖Ω‖_{X₁} ≤ M` and `Ψ = quadrantPotential Ω`, `c = mixedCoefficient Ω` (= `Ψ_xy(0)`) and
`d = quarticCoefficient Ω` (the coefficient `∂₁₁₁₂Ψ(0)` of (4.26)),

* `|∂ₗ∂ₖΨ(x) - (c mₖₗ + d ∂ₖ∂ₗG(x))| ≤ C M |x|^{5/2}` for `|x| ≤ 1`, `G = (x₀³x₁ - x₀x₁³)/6`;
* `|∂ₗ∂ₖΨ(x) - c mₖₗ| ≤ C M min(|x|², 1)`,

at every point of the open upper half-plane, `mₖₗ = 1 - δₖₗ`. -/
theorem exists_hessian_expansion : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M →
    (∀ x : ℝ^2, 0 < x 1 → ‖x‖ ≤ 1 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] (quadrantPotential Ω))) x -
          (mixedCoefficient Ω * (if k = l then 0 else 1) +
            quarticCoefficient Ω * quarticHessian k l x)| ≤ C * M * ‖x‖ ^ (5 / 2 : ℝ)) ∧
    ∀ x : ℝ^2, 0 < x 1 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] (quadrantPotential Ω))) x - mixedCoefficient Ω * (if k = l then 0 else 1)| ≤
        C * M * min (‖x‖ ^ 2) 1 := by
  obtain ⟨Cx, hCx, hX⟩ := exists_weighted_hypotheses
  obtain ⟨C₁, hC₁, hW₁⟩ := IncompressibleFlow.exists_abs_hessian_sub_expansion_le
    (α := 1 / 2) (a := 29 / 10) (b := 1 / 16) (γ := 2) (ε := 1 / 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hW₂⟩ := IncompressibleFlow.exists_abs_hessian_sub_mixed_le
    (α := 1 / 2) (a := 29 / 10) (b := 1 / 16) (γ := 2) (ε := 1 / 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(2 * C₁ + C₂) * Cx, by positivity, fun Ω M h ↦ ⟨fun x hx hx1 k l ↦ ?_,
    fun x hx k l ↦ ?_⟩⟩
  · have hM := h.nonneg
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hx
    have hw := hW₁ h.isHolderVorticity (hX h).1 (hX h).2 x hx hx1 k l
    have e1 : ‖x‖ ^ (29 / 10 : ℝ) ≤ ‖x‖ ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hx1 (by norm_num)
    have e2 : ‖x‖ ^ ((2 : ℝ) + 1 / 2) = ‖x‖ ^ (5 / 2 : ℝ) := by norm_num
    rw [e2] at hw
    have hp : 0 ≤ ‖x‖ ^ (5 / 2 : ℝ) := by positivity
    calc _ ≤ C₁ * (Cx * M) * (‖x‖ ^ (29 / 10 : ℝ) + ‖x‖ ^ (5 / 2 : ℝ)) := hw
      _ ≤ C₁ * (Cx * M) * (2 * ‖x‖ ^ (5 / 2 : ℝ)) := by gcongr; linarith
      _ ≤ (2 * C₁ + C₂) * Cx * M * ‖x‖ ^ (5 / 2 : ℝ) := by
          have : 0 ≤ C₂ * Cx * M * ‖x‖ ^ (5 / 2 : ℝ) := by positivity
          nlinarith
  · have hM := h.nonneg
    have hw := hW₂ h.isHolderVorticity (hX h).1 (hX h).2 x hx k l
    have hm : 0 ≤ min (‖x‖ ^ 2) 1 := le_min (by positivity) zero_le_one
    calc _ ≤ C₂ * (Cx * M) * min (‖x‖ ^ 2) 1 := hw
      _ ≤ (2 * C₁ + C₂) * Cx * M * min (‖x‖ ^ 2) 1 := by
          have : 0 ≤ 2 * C₁ * Cx * M * min (‖x‖ ^ 2) 1 := by positivity
          nlinarith

/-- **The coefficients of Lemma 6.11 from the growing-weight sup.** For a source `Ω` continuous on
the closed upper half-plane and odd in `x₀` with `‖Ω φ_{g,1}‖_∞ ≤ M`,
`|mixedCoefficient Ω| ≤ 66 M` and `|quarticCoefficient Ω| ≤ 77 M`: Part I, Lemma 6.11,
`|Ψ_xy(0)|, |∂₁₁₁₂Ψ(0)| ≲ ‖Ω φ_{g,1}‖_∞`. -/
theorem abs_coefficients_le (hM : 0 ≤ M) (hc : ContinuousOn Ω {y | 0 ≤ y 1})
    (hodd : ∀ y, 0 ≤ y 1 → Ω (𝐑 0 y) = -Ω y)
    (h : weightedNorm Ω (growWeight 0) ≤ ENNReal.ofReal M) :
    |mixedCoefficient Ω| ≤ 66 * M ∧ |quarticCoefficient Ω| ≤ 77 * M := by
  have hS : ∀ y : ℝ^2, 0 ≤ y 1 →
      |Ω y| ≤ M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) :=
    fun y hy ↦ abs_le_min_of_weightedNorm_le hM hc hodd h hy
  have h1 := IncompressibleFlow.abs_mixedCoefficient_le_of_le_min hS (by norm_num) (by norm_num)
  have h2 := IncompressibleFlow.abs_quarticCoefficient_le_of_le_min hS (by norm_num) (by norm_num)
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · have : 4 * (1 / (29 / 10 : ℝ) + 1 / (1 / 16)) ≤ 66 := by norm_num
    nlinarith
  · have : 48 * (1 / ((29 / 10 : ℝ) - 2) + 1 / (2 + 1 / 16)) ≤ 77 := by norm_num
    nlinarith

/-! ### The origin -/

/-- **The mixed coefficient at the origin** (Part I, Lemma 6.11 and (6.43)): for an `X₁` source,
`mixedDerivAtOrigin Ψ = mixedCoefficient Ω` (the interior limit of `∂₀∂₁Ψ`) and the strain
functional is `c_ω(Ω) = -mixedCoefficient Ω`. -/
theorem IsSource.mixedDerivAtOrigin_quadrantPotential (h : IsSource Ω M) :
    mixedDerivAtOrigin (quadrantPotential Ω) = mixedCoefficient Ω ∧
      strainAtOrigin Ω = -mixedCoefficient Ω := by
  obtain ⟨Cx, -, hX⟩ := exists_weighted_hypotheses
  refine ⟨(Euler.BoundaryBlowup.mixedDerivAtOrigin_quadrantPotential (α := 1 / 2)
    (a := 29 / 10) (b := 1 / 16) (γ := 2) (ε := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h.isHolderVorticity (hX h).1 (hX h).2).1,
    strainAtOrigin_eq_neg_mixedCoefficient Ω⟩

/-! ### Decay: (6.59a), (6.59b) and the two-dimensional part of (6.61a) -/

/-- The bounds (6.59a), (6.59b) with `b = 1/16`, `p = 1/6`, `α = 1/2`, for one constant. -/
private theorem exists_decay_of_weighted : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃K : ℝ⦄,
    (∀ y, 0 ≤ y 1 → f (𝐑 0 y) = -f y) →
    (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ K * (1 + ‖y‖) ^ (-(1 / 16) : ℝ)) →
    (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(1 + ‖y‖) ^ (-(1 / 6) : ℝ) * f y - (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * f z| ≤
        K * ‖y - z‖ ^ (1 / 2 : ℝ)) →
    ∀ x : ℝ^2, 0 < x 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] (quadrantPotential f))) x| ≤
        C * K * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[1] (quadrantPotential f)) x| ≤ C * K * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[0] (quadrantPotential f)) x| ≤ C * K * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |quadrantPotential f x| ≤ C * K * |x 0| * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C₁, hC₁, hT₁⟩ := IncompressibleFlow.exists_abs_hessian_le_of_weighted
    (α := 1 / 2) (b := 1 / 16) (p := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hT₂⟩ := IncompressibleFlow.exists_abs_quotients_le_of_weighted
    (α := 1 / 2) (b := 1 / 16) (p := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have e : (-((1 : ℝ) / 16 / 2)) = -(1 / 32) := by norm_num
  refine ⟨C₁ + C₂, by positivity, fun f K hodd hS hH x hx ↦ ?_⟩
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hS 0 (by simp))
    have hp : 0 < (1 + ‖(0 : ℝ^2)‖) ^ (-(1 / 16) : ℝ) := by positivity
    exact nonneg_of_mul_nonneg_left this hp
  have hw : 0 ≤ (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by positivity
  have h1 := hT₁ hodd hS hH x hx
  obtain ⟨q1, q2, q3⟩ := hT₂ hodd hS hH x hx
  simp only [e] at h1 q1 q2 q3
  refine ⟨fun k l ↦ (h1 k l).trans ?_, q1.trans ?_, q2.trans ?_, q3.trans ?_⟩
  · have : 0 ≤ C₂ * K * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by positivity
    nlinarith
  · have : 0 ≤ C₁ * K * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by positivity
    nlinarith
  · have : 0 ≤ C₁ * K * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
      have := hx.le
      positivity
    nlinarith
  · have : 0 ≤ C₁ * K * |x 0| * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
      have := hx.le
      positivity
    nlinarith

/-- **Part I (6.59a), (6.59b) for `X₁` sources.** There is `C` such that for every `X₁` source
`Ω` with `‖Ω‖_{X₁} ≤ M` and `Ψ = quadrantPotential Ω`, at every point of the open upper
half-plane, `|∂ₗ∂ₖΨ(x)| ≤ C M ⟨x⟩^{-1/32}`, `|∂₁Ψ(x)| ≤ C M |x₀| ⟨x⟩^{-1/32}`,
`|∂₀Ψ(x)| ≤ C M x₁ ⟨x⟩^{-1/32}` and `|Ψ(x)| ≤ C M |x₀| x₁ ⟨x⟩^{-1/32}`, `⟨x⟩ = 1 + |x|`: the
bounds of `∇²Ψ`, `u/x₀`, `v/x₁` and `Ψ/(x₀x₁)` with `u = -∂₁Ψ`, `v = ∂₀Ψ`. -/
theorem exists_decay_of_source : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M →
    ∀ x : ℝ^2, 0 < x 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] (quadrantPotential Ω))) x| ≤
        C * M * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[1] (quadrantPotential Ω)) x| ≤ C * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[0] (quadrantPotential Ω)) x| ≤ C * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |quadrantPotential Ω x| ≤ C * M * |x 0| * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C₀, hC₀, hD⟩ := exists_decay_of_weighted
  obtain ⟨Cw, hCw, hW⟩ := exists_weighted
  refine ⟨C₀ * Cw, by positivity, fun Ω M h x hx ↦ ?_⟩
  have hd := hD h.odd (hW h).1 (hW h).2 x hx
  simp only [← mul_assoc] at hd
  exact hd

/-- **Part I (6.61a), two-dimensional part.** There is `C` such that for every source `f`
continuous on the closed upper half-plane and odd in `x₀` with `‖|x|²/⟨x⟩² f‖_{X₁} ≤ M` and
`Ψ = quadrantPotential f`, at every point of the open upper half-plane,
`|∂ₗ∂ₖΨ(x)| ≤ C M ⟨x⟩^{-1/32}`, `|∂₁Ψ(x)| ≤ C M |x₀| ⟨x⟩^{-1/32}`, `|∂₀Ψ(x)| ≤ C M x₁ ⟨x⟩^{-1/32}`
and `|Ψ(x)| ≤ C M |x₀| x₁ ⟨x⟩^{-1/32}`. -/
theorem exists_decay_of_mul : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, 0 ≤ M →
    ContinuousOn f {y | 0 ≤ y 1} → (∀ y, 0 ≤ y 1 → f (𝐑 0 y) = -f y) →
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M →
    ∀ x : ℝ^2, 0 < x 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] (quadrantPotential f))) x| ≤
        C * M * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[1] (quadrantPotential f)) x| ≤ C * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[0] (quadrantPotential f)) x| ≤ C * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |quadrantPotential f x| ≤ C * M * |x 0| * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C₀, hC₀, hD⟩ := exists_decay_of_weighted
  obtain ⟨Cw, hCw, hW⟩ := exists_weighted_of_mul
  refine ⟨C₀ * Cw, by positivity, fun f M hM hf hodd hn x hx ↦ ?_⟩
  have hd := hD hodd (hW hM hf hodd hn).1 (hW hM hf hodd hn).2 x hx
  simp only [← mul_assoc] at hd
  exact hd

/-! ### (6.60), Hölder part -/

/-- **Part I (6.60), Hölder part, for the weighted class of (6.61a).** There is `C` such that for
every `f` continuous on the closed upper half-plane, odd in `x₀`, with `‖|x|²/⟨x⟩² f‖_{X₁} ≤ M`
and globally `1/2`-Hölder on the closed upper half-plane with constant `L`,
`|∂ₗ∂ₖΨ(x) - ∂ₗ∂ₖΨ(z)| ≤ C L |x - z|^{1/2}` on the open upper half-plane,
`Ψ = quadrantPotential f`. The class contains the truncated profile, which vanishes only to first
order at the origin and so is not in `X₁`, and the finite-rank part, whose quadratic jet `x y` need
not vanish. -/
theorem exists_abs_hessian_sub_le_of_holder_of_mul : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M L : ℝ⦄, 0 ≤ M → ContinuousOn f {y | 0 ≤ y 1} →
    (∀ y, 0 ≤ y 1 → f (𝐑 0 y) = -f y) →
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M →
    (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ L * ‖y - z‖ ^ (1 / 2 : ℝ)) →
    ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] (quadrantPotential f))) x - (∂[l] (∂[k] (quadrantPotential f))) z| ≤
        C * L * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hT⟩ := IncompressibleFlow.exists_abs_hessian_sub_le_of_holder (α := 1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨Cw, hCw, hW⟩ := exists_weighted_of_mul
  refine ⟨C, hC, fun f M L hM hf hodd hn hL ↦ hT (isHolderVorticity_of_mul hM hf hodd hn)
    (B := Cw * M) (fun y hy ↦ ?_) hL⟩
  have h1 : (1 + ‖y‖) ^ (-(1 / 16) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  exact ((hW hM hf hodd hn).1 y hy).trans (mul_le_of_le_one_right (by positivity) h1)

/-! ### The half-plane stream function -/

/-- **A function bounded by `B |x₀| x₁ ⟨x⟩^{-1/32}` is `o(|x|²)`** at infinity on the closed upper
half-plane, if it vanishes on the boundary. -/
theorem isLittleO_sq_of_abs_le {g : ℝ^2 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x : ℝ^2, 0 < x 1 → |g x| ≤ B * |x 0| * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hzero : ∀ x : ℝ^2, x 1 = 0 → g x = 0) :
    g =o[cocompact (ℝ^2) ⊓ 𝓟 {x : ℝ^2 | 0 ≤ x 1}] (fun x ↦ ‖x‖ ^ 2) := by
  have hle : ∀ x : ℝ^2, 0 ≤ x 1 →
      |g x| ≤ B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * ‖x‖ ^ 2 := by
    intro x hx
    rcases hx.lt_or_eq with hx | hx
    · have hq := hbound x hx
      have h0 : |x 0| ≤ ‖x‖ := abs_apply_le_norm x 0
      have h1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
      have hw : 0 ≤ B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by positivity
      calc |g x| ≤ B * |x 0| * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := hq
        _ = B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * (|x 0| * x 1) := by ring
        _ ≤ B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * ‖x‖ ^ 2 := by
            gcongr
            rw [sq]
            exact mul_le_mul h0 h1 hx.le (norm_nonneg _)
    · rw [hzero x hx.symm, abs_zero]
      positivity
  have ht : Tendsto (fun x : ℝ^2 ↦ B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) (cocompact (ℝ^2))
      (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ^2 ↦ 1 + ‖x‖) (cocompact (ℝ^2)) atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop
    have h2 := (tendsto_rpow_neg_atTop (y := 1 / 32) (by norm_num)).comp h1
    simpa using h2.const_mul B
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hev : ∀ᶠ x in cocompact (ℝ^2) ⊓ 𝓟 {x | 0 ≤ x 1},
      B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ ε ∧ x ∈ {x : ℝ^2 | 0 ≤ x 1} :=
    ((ht.eventually (ge_mem_nhds hε)).filter_mono inf_le_left).and
      (mem_inf_of_right (mem_principal_self _))
  filter_upwards [hev] with x ⟨hxε, hx⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 2)]
  exact (hle x hx).trans (mul_le_mul_of_nonneg_right hxε (by positivity))

/-- **The stream function of an `X₁` source is its half-plane stream function**: the grouped
quadrant potential is `C²` within the closed upper half-plane, solves `-ΔΨ = Ω` in the open
half-plane, vanishes on the boundary, is odd in `x₀` and is `o(|x|²)` at infinity (it is even
`O(|x₀| x₁ ⟨x⟩^{-1/32})`). This is the normalization that Lemmas 6.11 and 6.12 presuppose. -/
theorem IsSource.isHalfPlaneStream (h : IsSource Ω M) :
    IsHalfPlaneStream Ω (quadrantPotential Ω) where
  contDiffOn := h.isHolderVorticity.contDiffOn_quadrantPotential
  poisson x hx := by
    have hx1 : 0 < x 1 := by rw [upperHalfPlane_eq_setOf] at hx; exact hx
    exact h.isHolderVorticity.neg_laplacian_quadrantPotential hx1
  boundary x₁ := quadrantPotential_of_eq_zero Ω (by simp)
  odd x _ := quadrantPotential_coordinateReflection_zero Ω x
  growth := by
    obtain ⟨C, hC, hD⟩ := exists_decay_of_source
    exact isLittleO_sq_of_abs_le (mul_nonneg hC h.nonneg) (fun x hx ↦ (hD h x hx).2.2.2)
      fun x hx ↦ quadrantPotential_of_eq_zero Ω hx

/-- **The stream function of a source of the weighted class of (6.61a) is its half-plane stream
function**: for `f` continuous on the closed upper half-plane, odd in `x₀`, with
`‖|x|²/⟨x⟩² f‖_{X₁} ≤ M`, the grouped quadrant potential is the half-plane stream of `f`. -/
theorem isHalfPlaneStream_quadrantPotential_of_mul {f : ℝ^2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContinuousOn f {y | 0 ≤ y 1}) (hodd : ∀ y, 0 ≤ y 1 → f (𝐑 0 y) = -f y)
    (hn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M) :
    IsHalfPlaneStream f (quadrantPotential f) := by
  have hV : IsHolderVorticity (1 / 2) f := isHolderVorticity_of_mul hM hf hodd hn
  obtain ⟨C, hC, hD⟩ := exists_decay_of_mul
  exact
    { contDiffOn := hV.contDiffOn_quadrantPotential
      poisson := fun x hx ↦ by
        have hx1 : 0 < x 1 := by rw [upperHalfPlane_eq_setOf] at hx; exact hx
        exact hV.neg_laplacian_quadrantPotential hx1
      boundary := fun x₁ ↦ quadrantPotential_of_eq_zero f (by simp)
      odd := fun x _ ↦ quadrantPotential_coordinateReflection_zero f x
      growth := isLittleO_sq_of_abs_le (mul_nonneg hC hM)
        (fun x hx ↦ (hD hM hf hodd hn x hx).2.2.2) fun x hx ↦ quadrantPotential_of_eq_zero f hx }

end Euler.BoundaryBlowup
