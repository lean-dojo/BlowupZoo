/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InnerComparisons
public import EulerBlowup.Boundary.Stability.FiniteRankSpan
public import EulerBlowup.Boundary.Stability.FarFieldBounds
public import PDE.FDeriv.Reflection.Local
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The coupling of `η` to `ξ` beyond `|x| = ν/2` (the field `farXi`)

## Motivation

Beyond the circle `|x| = ν/2` the Euler energy controls `ξ₁` only with the far weights, which
are weaker than the Boussinesq weights. The equation of `η` contains `ξ₁` and `∂ᵧθ̄₀` multiplied
by gradients of the velocity. Are these terms still small in the weights of `η`? (step 4 of the
Euler outline, Part I, Section 6.4.8; questions `bb-steps` and `bb-euler`)

## The idea

In the weighted sup estimates of `η₁` for 3D Euler, Chen and Hou, Part I, Section 6.4.8 ("Other
estimates involving `ξ₁`"), the variables `ξ₁` and `∂ᵧθ̄₀` enter the `η`-equation through
`v_x ξ`, `v̄_x ξ`, `v_x ∂ᵧθ̄₀` and `v̄_x ∂ᵧθ̄₀`, with the 3D velocities `v`, `v̄` of the
perturbation and of the truncated profile. Beyond `|x| = ν/2` the weights of `ξ₁` are the far
weights `ρ_{3,m} = p₆₅ |x|^{1/7}`, `p₉₂ |x|^{α_{g,n}}`, and the weights `ρ₂ = φ₂, φ_{g,2}` of `η`
are at most `64 (ρ_{3,m} + |x₀|^{-1/2} ψ₁)` (`decayWeight_one_le_farWeight`). This module proves
the field `farXi` of `InnerComparisons`,
`ρ₂ (|v_x| + |v̄_x|) (|ξ₁| + |∂ᵧθ̄₀|) ≤ K (δ + ν^{-γ})` for `|x| ≥ ν/2`, `γ ≤ 1/32`.

* Beyond the active radius `2 S(t) + 2 L + 1` both `ξ₁` and `∂ᵧθ̄₀` vanish: the solution
  temperature, the truncated profile and the modes vanish there.
* With `ρ_{3,m}`: `|v_x|, |v̄_x| ≲ ⟨x⟩^{-1/32}` (6.61b), `ρ_{3,m} |ξ₁| ≤ E_*/μ_{g,3}` (`E_{4,m}`)
  and `ρ_{3,m} |∂ᵧθ̄₀| ≲ ⟨x⟩^{1/2 - 2/3}`.
* With `|x₀|^{-1/2} ψ₁`: `v_x(0, y) = 0`, because `v_x = ∂₀²φ` is odd in `x₀`, so the Hölder
  estimates of the velocity gradient give `|x₀|^{-1/2} ψ₁ |v_x| ≲ 1`: (6.62b) for the `X₁` part
  `ω₁` (the foot `(0, x₁)` is at distance at least `1` from the origin), and the weighted-class
  (6.62c) for `ω̂₂` and `ω̄₀`, which are not in `X₁` (the quadratic jet of `ω̂₂` need not vanish,
  the leading term of `ω̄₀` is linear), with their Hölder constants on the closed half-plane
  uniform in time and in `ν`; and `|ξ₁| + |∂ᵧθ̄₀| ≲ |x|^{-1/7}` (`farWeight_ge`).

Part I, Section 6.4.8 prints `ρ_{3,m} ≳ |x|^{1/4}`, which is false for
`ρ_{3,m} = p₆₅ |x|^{1/7}`. The argument closes with the exponent `1/7`, since all the terms are
`O(⟨x⟩^{-1/32} + |x|^{-1/7})`.

## Main results

* `exists_farXiComparison`: the field `farXi`. For `γ ≤ 1/32` there are `K ≥ 0` and `ν₁ ≥ 1`,
  chosen before `ν`, `δ`, the history and the time, such that under the bootstrap premise on
  `[0, t]` the product `ρ (|v_x| + |v̄_x|) (|ξ₁| + |∂ᵧθ̄₀|)` is at most `K (δ + ν^{-γ})` at every
  point of the quadrant with `|x| ≥ ν/2`, for `ρ = φ₂` and `ρ = φ_{g,2}` (all profiles with
  `P.Spec`, all data and budgets with the bundle and the vorticity budgets of the modes, all
  cutoffs and histories).
* `exists_velocity_far_le`: there are `A`, `H` and `ν₁ ≥ 4` such that, inside the active radius
  and beyond `|x| = ν/2`, `|v_x| + |v̄_x| ≤ A ⟨x⟩^{-1/32}` and
  `|x₀|^{-1/2} ψ₁ (|v_x| + |v̄_x|) ≤ H` (the same scope, for a truncation cutoff `χ`).
* `SplitHistory.IsBootstrapHistory.remainder_xi_eq_zero`: `ξ₁` and `∂ᵧθ̄₀` vanish on the quadrant
  beyond the active radius (all bootstrap histories, with `P.Spec` and the bundle).
* `SplitHistory.IsSupportedHistory.temperature_eq_zero`: the solution temperature vanishes on
  the closed upper half-plane beyond `2 S(t)` (all supported histories).
* `partialDeriv_rescaledVelocity_one_eq_zero`: `v_x(0, y) = 0` for `y > 0` when the stream is
  `C²` and odd in `x₀` (all such streams).

## Relations

The field and the active radius `SplitHistory.activeRadius` are in `InnerComparisons.lean`,
with the weight comparisons `decayWeight_one_le_farWeight` and `farWeight_ge`. The velocity
estimates (6.61b), (6.62b) and (6.62c) are those of the folder `Velocity`
(`exists_abs_rescaledVelocity_le_of_weight`, `exists_abs_rescaledVelocity_le_of_sourceNorm`,
`exists_rescaledVelocity_holder_of_mul`). The Hölder constants of the sources are
`SplitHistory.exists_finiteRankPart_omega_le` (`FiniteRankSpan.lean`) and
`exists_holder_truncatedProfile_fst` (`ProfileBounds.lean`); the weighted class of the vorticity
comes from
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`), and the bounds of the
truncated temperature from `exists_norm_iteratedFDeriv_truncatedTemperature_le`
(`FarFieldBounds.lean`).

`exists_innerComparisons` (`InnerInputs.lean`) uses `exists_farXiComparison` for the field
`farXi`, and `exists_farXiProfileComparison` (`FarXiProfileComparison.lean`) uses it together
with `partialDeriv_rescaledVelocity_one_eq_zero` for the field `farXiProfile` of
`OnePointComparisons`. No other module uses the remaining results.

## What stays open

The vorticity budgets of the modes (`ModeVorticityCertificates`) are a hypothesis, with `P.Spec`
and the bundle. The constants `K`, `A`, `H` and the thresholds are not computed. If `χ` is not a
truncation cutoff there is no bootstrap history and `exists_farXiComparison` holds with `K = 0`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.61), (6.62), (6.74),
  Section 6.4.8.
-/

@[expose] public noncomputable section

open PDE (norm_partialDeriv_le_norm_fderiv)

open PDE (partialDeriv_congr_nhds partialDeriv_const)

open EuclideanSpace (abs_apply_le_norm)
open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-! ### The axis -/

/-- **`v_x` vanishes on the axis**: for `φ` `C²` and odd in `x₀` on the closed upper half-plane,
the derivative `∂₀v = ∂₀²φ` of the second component `v = ∂₀φ` of the 3D velocity vanishes at the
points `(0, y)`, `y > 0`: two derivatives in the reflected coordinate keep `φ` odd. -/
theorem partialDeriv_rescaledVelocity_one_eq_zero {c : ℝ} {φ : ℝ^2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hodd : IsTangentiallyOdd φ) {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 < p 1) :
    (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) p = 0 := by
  have hv : (fun y ↦ rescaledVelocity c φ y 1) = ∂[(0 : Fin 2)] φ := by
    funext y; simp [rescaledVelocity]
  rw [hv]
  set U := {y : ℝ^2 | 0 < y 1} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hσ : ∀ x ∈ U, PDE.Common.coordinateReflection 0 x ∈ U := fun x hx ↦ by
    change 0 < (PDE.Common.coordinateReflection 0 x) 1
    rw [coordinateReflection_zero_apply_one]; exact hx
  have h0 : PDE.Common.IsReflectionEigenfunctionOn U 0 (-1) φ := fun x hx ↦ by
    rw [hodd x (le_of_lt hx)]; ring
  have h1 := h0.partialDeriv_same hUo hσ (hφ.differentiable (by norm_num)).differentiableOn
  have hd1 : DifferentiableOn ℝ (∂[(0 : Fin 2)] φ) U :=
    ((hφ.partialDeriv (k := 1) 0).differentiable (by norm_num)).differentiableOn
  have h2 := h1.partialDeriv_same hUo hσ hd1
  rw [neg_neg] at h2
  exact PDE.Common.IsReflectionEigenfunctionOn.eq_zero_of_apply_eq_zero
    (show PDE.Common.IsReflectionEigenfunctionOn U 0 (-1) _ from h2) hp1 hp0

/-! ### Beyond the active radius -/

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}

/-- **The solution temperature vanishes beyond twice the support size** on the closed upper
half-plane (Definition 6.2 and the support control of the rescaled system), as the vorticity
(`IsSupportedHistory.perturbation_omega_eq_zero`). -/
theorem IsSupportedHistory.temperature_eq_zero (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2} (hx : 0 ≤ x 1) (hxS : 2 * S.support t ≤ ‖x‖) :
    S.sol.temperature x t = 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT ht
  have hsol := hA.solution
  have hc := hsol.scale_pos t ht'
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hlt : S.support t < ‖x‖ := by linarith
  by_cases hcell : x ∈ cell 2 (S.scale t)
  · refine (eq_zero_of_supportSize_lt ⟨1 / (2 * S.scale t), by positivity, fun y hy hρ ↦ ?_⟩
      hcell hlt).1
    have := hsol.support t ht' y hy.2.1 hρ
    exact ⟨this.2, this.1⟩
  · have hfar : 1 / S.scale t < ‖x‖ := by
      simp only [cell, mem_ofPred_eq, not_and_or, not_le] at hcell
      rcases hcell with h0 | h1 | h1
      · rw [show (2 : ℝ) / (2 * S.scale t) = 1 / S.scale t by field_simp] at h0
        exact h0.trans_le (abs_apply_le_norm x 0)
      · exact absurd hx (not_le.2 h1)
      · exact h1.trans_le ((le_abs_self _).trans (abs_apply_le_norm x 1))
    have h2 : 1 / (2 * S.scale t) ≤ ‖x‖ := by
      refine le_trans ?_ hfar.le
      rw [div_le_div_iff₀ (by positivity) hc]
      linarith
    exact (hsol.support t ht' x hx h2).2

/-- **`ξ₁` and `∂ᵧθ̄₀` vanish beyond the active radius**: at a point of the quadrant with
`|x| ≥ 2 S(t) + 2 L + 1` on the horizon of a bootstrap history, the solution temperature and the
truncated temperature vanish near `x` (beyond `2 S(t)` and `2ν ≤ 2 S(t)`), and `Ŵ₂ = 0` beyond the
box of the modes, so `∂ᵧθ̄₀(x) = 0` and `ξ₁(x) = ∂ᵧθ(x) - ∂ᵧθ̄₀(x) = 0`. -/
theorem IsBootstrapHistory.remainder_xi_eq_zero (h : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (C : Certificates P D B) (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    {x : ℝ^2} (hx : x ∈ quadrant) (hxR : S.activeRadius B t ≤ ‖x‖) :
    (S.remainder t).xi x = 0 ∧ (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x = 0 := by
  simp only [SplitHistory.activeRadius] at hxR
  have hS := h.toIsSupportedHistory
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := hS.admissible
  have hχ := hA.cutoff
  have hL := le_max_left B.spaceTime.support 0
  have hL0 := le_max_right B.spaceTime.support 0
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hopen : IsOpen {y : ℝ^2 | 0 < y 1 ∧ 2 * S.support t < ‖y‖} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).and
      (isOpen_lt continuous_const continuous_norm)
  have hxo : x ∈ {y : ℝ^2 | 0 < y 1 ∧ 2 * S.support t < ‖y‖} := ⟨hx.2, by linarith⟩
  have hθ0 : (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x = 0 := by
    have hev : (truncatedProfile P χ ν).2 =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hxo] with y hy
      exact (truncatedProfile_eq_zero hχ hν (by linarith [hy.2])).2
    rw [partialDeriv_congr_nhds 1 hev, partialDeriv_const]
  have hθs : (∂[(1 : Fin 2)] (fun y ↦ S.sol.temperature y t)) x = 0 := by
    have hev : (fun y ↦ S.sol.temperature y t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hxo] with y hy
      exact hS.temperature_eq_zero ht hy.1.le hy.2.le
    rw [partialDeriv_congr_nhds 1 hev, partialDeriv_const]
  obtain ⟨-, hθy⟩ := h.partialDeriv_temperature_eq hP hχ C.spaceTime ht hx.2
    (by linarith)
  refine ⟨?_, hθ0⟩
  rw [hθs, hθ0, zero_add] at hθy
  exact hθy.symm

end SplitHistory

/-! ### The velocity gradients beyond `|x| = ν/2` -/

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ}

/-- `∂₀v = ∂₀²φ` for the second component `v = ∂₀φ` of the 3D velocity. -/
private theorem partialDeriv_rescaledVelocity_one_eq (c : ℝ) (φ : ℝ^2 → ℝ) :
    (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) = ∂[(0 : Fin 2)] (∂[(0 : Fin 2)] φ) := by
  congr 1

/-- `|g(x)| ≤ A |x₀|^{1/2}` from the Hölder bound `|g(x) - g(z)| ≤ A |x - z|^{1/2}` at the foot
`z = (0, x₁)` where `g(z) = 0`. -/
private theorem abs_le_of_foot {g : ℝ^2 → ℝ} {x : ℝ^2} {A : ℝ}
    (hz : g (EuclideanSpace.single 1 (x 1)) = 0)
    (h : |g x - g (EuclideanSpace.single 1 (x 1))| ≤
      A * ‖x - EuclideanSpace.single 1 (x 1)‖ ^ (1 / 2 : ℝ)) :
    |g x| ≤ A * |x 0| ^ (1 / 2 : ℝ) := by
  rwa [hz, sub_zero, norm_sub_single_one] at h

/-- Near the axis far from the origin the foot `(0, x₁)` is at distance at least `1` from the
origin: `x₁ ≥ 1` for `x` in the quadrant with `|x| ≥ 2` and `x₀ < 1`. -/
private theorem one_le_apply_one {x : ℝ^2} (hx : x ∈ quadrant) (h2 : 2 ≤ ‖x‖) (h0 : x 0 < 1) :
    1 ≤ x 1 := by
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [sq_abs]
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  nlinarith

/-- `|x₀|^{-1/2} |x₀|^{1/2} = 1` for `x₀ > 0`. -/
private theorem rpow_neg_half_mul_rpow_half {u : ℝ} (hu : 0 < u) :
    u ^ (-(1 / 2) : ℝ) * u ^ (1 / 2 : ℝ) = 1 := by
  rw [← Real.rpow_add hu]; norm_num

/-- A weighted bound at a point: `u^{-1/2} ψ v ≤ 2 K` when `ψ ≤ 2`, `0 ≤ v` and
`v ≤ K u^{1/2}`, for `u > 0`. -/
private theorem rpow_neg_half_mul_le {u ψ v K : ℝ} (hu : 0 < u) (hψ2 : ψ ≤ 2) (hv0 : 0 ≤ v)
    (hv : v ≤ K * u ^ (1 / 2 : ℝ)) : u ^ (-(1 / 2) : ℝ) * ψ * v ≤ 2 * K := by
  have hu0 : 0 ≤ u ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hu.le _
  calc u ^ (-(1 / 2) : ℝ) * ψ * v ≤ u ^ (-(1 / 2) : ℝ) * 2 * (K * u ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = 2 * K * (u ^ (-(1 / 2) : ℝ) * u ^ (1 / 2 : ℝ)) := by ring
    _ = 2 * K := by rw [rpow_neg_half_mul_rpow_half hu, mul_one]

/-- The weighted axis bound `|x₀|^{-1/2} ψ₁ |V(x)| ≤ (C_b + 2 C_X) M₀` at a point `x` of the
quadrant with `|x| ≥ 2`, for a function `V` that vanishes at the foot `z = (0, x₁)`: near the
axis (`x₀ < 1`, so `|z| ≥ 1`) from a weighted two-point bound between `x` and `z`, and away from
the axis from a sup bound. -/
private theorem remainder_axis_le {V : ℝ^2 → ℝ} {x : ℝ^2} {Cb CX M₀ : ℝ} (hx : x ∈ quadrant)
    (hx2 : 2 ≤ ‖x‖) (hCb : 0 ≤ Cb) (hCX : 0 ≤ CX) (hM₀0 : 0 ≤ M₀)
    (hVz : V (EuclideanSpace.single 1 (x 1) : ℝ^2) = 0)
    (hhol : 1 ≤ ‖(EuclideanSpace.single 1 (x 1) : ℝ^2)‖ →
      |holderWeight 0 x * V x - holderWeight 0 (EuclideanSpace.single 1 (x 1) : ℝ^2) *
        V (EuclideanSpace.single 1 (x 1) : ℝ^2)| ≤
        Cb * M₀ * ‖x - (EuclideanSpace.single 1 (x 1) : ℝ^2)‖ ^ (1 / 2 : ℝ))
    (hsx : |V x| ≤ CX * M₀ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) :
    |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |V x| ≤ (Cb + 2 * CX) * M₀ := by
  set z : ℝ^2 := EuclideanSpace.single 1 (x 1) with hzdef
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have hxn1 : 1 ≤ ‖x‖ := by linarith
  have hψ0 : 0 ≤ holderWeight 0 x := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).le
  have hψ2 : holderWeight 0 x ≤ 2 := holderWeight_zero_le_two hxn1
  have hax0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hρ1 : (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  rcases lt_or_ge (x 0) 1 with hx01 | hx01
  · -- the foot is at distance at least `1` from the origin
    have hz1n : 1 ≤ ‖z‖ := by
      rw [hzdef, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hx1]
      exact one_le_apply_one hx hx2 hx01
    have h := hhol hz1n
    rw [hVz, mul_zero, sub_zero, norm_sub_single_one, abs_mul, abs_of_nonneg hψ0] at h
    calc |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |V x|
        = |x 0| ^ (-(1 / 2) : ℝ) * (holderWeight 0 x * |V x|) := by ring
      _ ≤ |x 0| ^ (-(1 / 2) : ℝ) * (Cb * M₀ * |x 0| ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h hax0
      _ = Cb * M₀ * (|x 0| ^ (-(1 / 2) : ℝ) * |x 0| ^ (1 / 2 : ℝ)) := by ring
      _ = Cb * M₀ := by rw [rpow_neg_half_mul_rpow_half (abs_pos.2 hx0.ne'), mul_one]
      _ ≤ (Cb + 2 * CX) * M₀ := by
          have : 0 ≤ 2 * CX * M₀ := by positivity
          linarith [show (Cb + 2 * CX) * M₀ = Cb * M₀ + 2 * CX * M₀ by ring]
  · -- away from the axis
    have ha1 : |x 0| ^ (-(1 / 2) : ℝ) ≤ 1 := by
      rw [abs_of_pos hx0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx01 (by norm_num)
    have hv : |V x| ≤ CX * M₀ := hsx.trans (by
      calc CX * M₀ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ CX * M₀ * 1 :=
            mul_le_mul_of_nonneg_left hρ1 (by positivity)
        _ = CX * M₀ := mul_one _)
    calc |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |V x| ≤ 1 * 2 * (CX * M₀) := by
          gcongr
      _ ≤ (Cb + 2 * CX) * M₀ := by
          have : 0 ≤ Cb * M₀ := by positivity
          linarith [show (Cb + 2 * CX) * M₀ = Cb * M₀ + 2 * CX * M₀ by ring]

/-- **The velocity gradients `v_x`, `v̄_x` beyond `|x| = ν/2`**, Part I, Section 6.4.8: from
`P.Spec`, the certificate bundle and the vorticity budgets of the modes there are `A`, `H` and
`ν₁ ≥ 4` such that under the bootstrap premise, at the points of the quadrant with `|x| ≥ ν/2`
inside the active radius `2 S(t) + 2 L + 1` (`SplitHistory.activeRadius`), the 3D velocities `v` of
the perturbation and `v̄` of the truncated profile satisfy `|v_x| + |v̄_x| ≤ A ⟨x⟩^{-1/32}` (6.61b)
and `|x₀|^{-1/2} ψ₁ (|v_x| + |v̄_x|) ≤ H`. For the second: `v_x` and `v̄_x` vanish on the axis; the
perturbation stream is split as `φ₁ + (φ - φ₁)`, with the `X₁` source `ω₁` handled by (6.62b) at the
foot `(0, x₁)` when `x₀ < 1` (then `x₁ ≥ 1`) and by the sup bound when `x₀ ≥ 1`, and the weighted
sources `ω̂₂` and `ω̄₀` by the weighted-class (6.62c) with their uniform Hölder constants. -/
theorem exists_velocity_far_le (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) (hχ : IsTruncationCutoff χ) {ν₂ : ℝ} :
    ∃ A H ν₁, 0 ≤ A ∧ 0 ≤ H ∧ 4 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ x ∈ quadrant, ν / 2 ≤ ‖x‖ → ‖x‖ < S.activeRadius B t →
        |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x| +
            |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y 1) x| ≤
          A * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
        |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x *
          (|(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x| +
            |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y 1) x|) ≤
          H := by
  obtain ⟨νs, Cs, hνs, -, hCs, hsup⟩ := exists_abs_rescaledVelocity_le_of_weight
  obtain ⟨νX, CX, hνX, -, hCX, hsupX⟩ := exists_abs_rescaledVelocity_le_of_sourceNorm
  obtain ⟨νb, Cb, hνb, -, hCb, hholX⟩ :=
    exists_abs_weighted_rescaledVelocity_sub_le_of_sourceNorm
  obtain ⟨νr, Cr, hνr, -, hCr, hholW⟩ := exists_rescaledVelocity_holder_of_mul
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨LP, hLP, hPLh⟩ := exists_holder_truncatedProfile_fst hP hχ
  obtain ⟨C₁, L₂, -, hL₂, hU⟩ := SplitHistory.exists_finiteRankPart_omega_le C
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set νm := min (min νs νX) (min (min νb νr) (1 / 256)) with hνm
  have hνm0 : 0 < νm := lt_min (lt_min hνs hνX) (lt_min (lt_min hνb hνr) (by norm_num))
  obtain ⟨CV, ν₁, hν₁, hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := max 4 (2 * (1 + L) / νm)) (le_trans (by norm_num) (le_max_left _ _))
  have hν₁4 : 4 ≤ ν₁ := (le_max_left _ _).trans hν₁
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set M₀ := E * K₁ + 5 / 3 * E with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set M := perturbationClassBound CV with hMdef
  have hM0 : 0 ≤ M := perturbationClassBound_nonneg CV
  set MV := max CV 0 with hMV
  have hMV0 : 0 ≤ MV := le_max_right _ _
  refine ⟨Cs * (M + MP), 2 * (Cr * (LP + MP)) + 2 * (Cr * (L₂ * MV + MV)) + (Cb + 2 * CX) * M₀,
    ν₁, by positivity, by positivity, hν₁4, fun ν hν δ hδ S t ht x hx hxν hxR ↦ ?_⟩
  simp only [SplitHistory.activeRadius] at hxR
  -- the parameters
  have hν4 : 4 ≤ ν := hν₁4.trans hν
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδm : 2 * (1 + L) * δ ≤ νm := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans hν₁))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  have h2δ : 2 * δ ≤ νm := by
    have : 0 ≤ 2 * L * δ := by positivity
    linarith
  obtain ⟨hEt, hV₁, hV₂⟩ := ht.finiteRankPart_omega_le C hFV hν hδ
  -- the streams and their sources
  obtain ⟨-, -, hIS₁, hcS', hsn, -, -⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht.mem hEt
  obtain ⟨hIS₂, h₂⟩ := hS.isSupportedRescaledStream_finiteRankPart hP C hν0 ht.mem hEt
  have hIS := hS.isSupportedRescaledStream_perturbation hP hν0 ht.mem
  have hIP := hS.isSupportedRescaledStream_profile hP hν1 ht.mem
  obtain ⟨hwX, hwL⟩ := hS.perturbation_omega_mem_weighted hP ht.mem hEt hV₁ hV₂
  obtain ⟨hPX, hPL⟩ := hPM ν hν1
  set c := S.scale t with hcdef
  have hc : 0 < c := hIS.scale_pos
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hc2S : c * (1 + 2 * S.support t) < νm := by
    have : c * (1 + 2 * S.support t) ≤ 2 * (c * (1 + S.support t)) := by
      have := mul_le_mul_of_nonneg_left (show 1 + 2 * S.support t ≤ 2 * (1 + S.support t) by
        linarith) hc.le
      linarith
    linarith
  have hc2ν : c * (1 + 2 * ν) < νm := by
    have : c * (1 + 2 * ν) ≤ 2 * (c * (1 + S.support t)) := by
      have := mul_le_mul_of_nonneg_left (show 1 + 2 * ν ≤ 2 * (1 + S.support t) by
        linarith) hc.le
      linarith
    linarith
  have hcS'm : c * (1 + (2 * S.support t + 2 * L + 1)) < νm := hcS'.trans_le hδm
  have hνms : νm ≤ νs := (min_le_left _ _).trans (min_le_left _ _)
  have hνmX : νm ≤ νX := (min_le_left _ _).trans (min_le_right _ _)
  have hνmb : νm ≤ νb := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνmr : νm ≤ νr := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνm256 : νm ≤ 1 / 256 := (min_le_right _ _).trans (min_le_right _ _)
  -- the point, its foot on the axis and the domain
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have hxn1 : 1 ≤ ‖x‖ := by linarith
  have hxR4 : ‖x‖ < cutoffRadius c 4 := by
    have h1 : c * (2 * S.support t + 2 * L + 1) < (4 ^ 4)⁻¹ := by
      have : c * (2 * S.support t + 2 * L + 1) ≤ c * (1 + (2 * S.support t + 2 * L + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      have h256 : ((4 : ℝ) ^ 4)⁻¹ = 1 / 256 := by norm_num
      rw [h256]; linarith
    exact hxR.trans (lt_cutoffRadius_of_mul_lt hc h1)
  set z : ℝ^2 := EuclideanSpace.single 1 (x 1) with hzdef
  have hz0 : z 0 = 0 := by simp [hzdef]
  have hz1 : z 1 = x 1 := by simp [hzdef]
  have hzR : ‖z‖ < cutoffRadius c 4 := (norm_single_one_le x).trans_lt hxR4
  have hψ0 : 0 ≤ holderWeight 0 x := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).le
  have hψ2 : holderWeight 0 x ≤ 2 := holderWeight_zero_le_two hxn1
  have hax0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hρ1 : (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hρ0 : 0 ≤ (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by positivity
  -- the sources of the perturbation and of the profile as functions on the plane
  set e := PDE.Analysis.evenReflection with hedef
  set ω := (S.perturbation P χ ν t).omega with hωdef
  set ωp := (truncatedProfile P χ ν).1 with hωpdef
  have he : ∀ f : ℝ^2 → ℝ, ∀ y : ℝ^2, 0 ≤ y 1 → e f y = f y := fun f y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  have hwX' : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * e ω x) ≤ ENNReal.ofReal M := by
    rw [← sourceNorm_congr (f := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x)
      fun y hy ↦ by simp only [he ω y hy.2.le]]
    exact hwX
  have hwL' : ∀ y : ℝ^2, 0 < y 1 → |e ω y| ≤ M * ‖y‖ := fun y hy ↦ by
    rw [he ω y hy.le]; exact hwL y hy
  have hPX' : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * e ωp x) ≤ ENNReal.ofReal MP := by
    rw [← sourceNorm_congr (f := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp x)
      fun y hy ↦ by simp only [he ωp y hy.2.le]]
    exact hPX
  have hPL' : ∀ y : ℝ^2, 0 < y 1 → |e ωp y| ≤ MP * ‖y‖ := fun y hy ↦ by
    rw [he ωp y hy.le]; exact hPL y hy.le
  have hPH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |e ωp y - e ωp z| ≤ LP * ‖y - z‖ ^ (1 / 2 : ℝ) :=
    fun y z hy hz ↦ by rw [he ωp y hy, he ωp z hz]; exact hPLh ν hν1 y z hy hz
  -- the finite-rank source
  set f := fun y ↦ e ω y - e (S.remainder t).omega y with hfdef
  have hfX : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal MV := by
    rw [← sourceNorm_congr (f := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) *
      (S.finiteRankPart P D χ ν t).omega x) fun y hy ↦ by simp only [hfdef, h₂ y hy.2.le]]
    exact hV₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hlinMV : ∀ y : ℝ^2, 0 < y 1 → |(S.finiteRankPart P D χ ν t).omega y| ≤ MV * ‖y‖ :=
    fun y hy ↦ (hV₂ y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hfL : ∀ y : ℝ^2, 0 < y 1 → |f y| ≤ MV * ‖y‖ := fun y hy ↦ by
    simp only [hfdef]; rw [h₂ y hy.le]; exact hlinMV y hy
  have hfH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |f y - f z| ≤ L₂ * MV * ‖y - z‖ ^ (1 / 2 : ℝ) := fun y z hy hz ↦ by
    simp only [hfdef]; rw [h₂ y hy, h₂ z hz]
    exact (hU χ ν ν₂ δ S hS t ht.mem MV hlinMV).2 y z hy hz
  -- the axis values
  have haxis : ∀ {ψ : ℝ^2 → ℝ} {g : ℝ^2 → ℝ} {R : ℝ}, IsSupportedRescaledStream c R g ψ →
      (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c ψ y 1) z = 0 := fun hψ ↦
    partialDeriv_rescaledVelocity_one_eq_zero hψ.stream.contDiff hψ.stream.odd hz0 (by
      rw [hz1]; exact hx1)
  -- the sup bounds
  have hvA : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.stream t) y 1) x| ≤
      Cs * M * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) :=
    (hsup hIS (hc2S.trans_le hνms) hM0 hwX' hwL' x hx1 hxR4).1 0 1
  have hvP : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.profileStream t) y 1) x| ≤
      Cs * MP * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) :=
    (hsup hIP (hc2ν.trans_le hνms) hMP hPX' hPL' x hx1 hxR4).1 0 1
  refine ⟨(add_le_add hvA hvP).trans (le_of_eq (by ring)), ?_⟩
  -- the profile part of the axis bound
  have hP2 : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.profileStream t) y 1) x| ≤
      Cr * (LP + MP) * |x 0| ^ (1 / 2 : ℝ) := by
    refine abs_le_of_foot (haxis hIP) ?_
    exact ((hholW hIP (hc2ν.trans_le hνmr) hPX' hPL' hPH 0 1).2 x z hx1 hxR4
      (by rw [hz1]; exact hx1) hzR)
  -- the finite-rank part
  have hF2 : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c
        (fun y ↦ S.stream t y - S.remainderStream t y) y 1) x| ≤
      Cr * (L₂ * MV + MV) * |x 0| ^ (1 / 2 : ℝ) := by
    refine abs_le_of_foot (haxis hIS₂) ?_
    exact ((hholW hIS₂ (hcS'm.trans_le hνmr) hfX hfL hfH 0 1).2 x z hx1 hxR4
      (by rw [hz1]; exact hx1) hzR)
  -- the remainder part
  have hR2 := remainder_axis_le (V := ∂[(0 : Fin 2)] fun y ↦
      rescaledVelocity c (S.remainderStream t) y 1) hx (by linarith) hCb hCX hM₀0 (haxis hIS₁)
    (fun hz1n ↦ (hholX hIS₁ (hcS'm.trans_le hνmb) hM₀0 hsn x z hx1 hxn1 hxR4
      (by rw [hz1]; exact hx1) hz1n hzR 0 1).1)
    ((hsupX hIS₁ (hcS'm.trans_le hνmX) hM₀0 hsn x hx1 hxR4).1 0 1)
  -- the split of the perturbation stream
  have hsplit : (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.stream t) y 1) x =
      (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.remainderStream t) y 1) x +
        (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c
          (fun y ↦ S.stream t y - S.remainderStream t y) y 1) x := by
    simp only [partialDeriv_rescaledVelocity_one_eq]
    have hsum : (fun y ↦ S.remainderStream t y + (S.stream t y - S.remainderStream t y)) =
        S.stream t := by funext y; ring
    have h := IncompressibleFlow.partialDeriv_partialDeriv_add (x := x) 0 0
      hIS₁.stream.contDiff.contDiffAt hIS₂.stream.contDiff.contDiffAt
    rw [hsum] at h
    exact h
  set vR := |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.remainderStream t) y 1) x|
  set vF := |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c
    (fun y ↦ S.stream t y - S.remainderStream t y) y 1) x|
  set vP := |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.profileStream t) y 1) x|
  have htri : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.stream t) y 1) x| ≤ vR + vF := by
    rw [hsplit]; exact abs_add_le _ _
  have haF : |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * vF ≤ 2 * (Cr * (L₂ * MV + MV)) :=
    rpow_neg_half_mul_le (abs_pos.2 hx0.ne') hψ2 (abs_nonneg _) hF2
  have haP : |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * vP ≤ 2 * (Cr * (LP + MP)) :=
    rpow_neg_half_mul_le (abs_pos.2 hx0.ne') hψ2 (abs_nonneg _) hP2
  have hw0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x := mul_nonneg hax0 hψ0
  calc |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x *
        (|(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.stream t) y 1) x| + vP)
      ≤ |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * (vR + vF + vP) := by gcongr
    _ = |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * vR +
        |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * vF +
        |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * vP := by ring
    _ ≤ (Cb + 2 * CX) * M₀ + 2 * (Cr * (L₂ * MV + MV)) + 2 * (Cr * (LP + MP)) := by
        gcongr
    _ = 2 * (Cr * (LP + MP)) + 2 * (Cr * (L₂ * MV + MV)) + (Cb + 2 * CX) * M₀ := by ring

/-! ### The field `farXi` -/

/-- `|x|^{-1/7} ≤ 2 ν^{-1/32}` beyond the circle `|x| = ν/2`, `ν ≥ 1`. -/
private theorem norm_rpow_neg_seventh_le {ν : ℝ} (hν : 1 ≤ ν) {x : ℝ^2} (hx : ν / 2 ≤ ‖x‖) :
    ‖x‖ ^ (-(1 / 7) : ℝ) ≤ 2 * ν ^ (-(1 / 32) : ℝ) := by
  have hν0 : 0 < ν := by linarith
  have h1 : ‖x‖ ^ (-(1 / 7) : ℝ) ≤ (ν / 2) ^ (-(1 / 7) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hx (by norm_num)
  have h2 : (ν / 2) ^ (-(1 / 7) : ℝ) = ν ^ (-(1 / 7) : ℝ) * 2 ^ (1 / 7 : ℝ) := by
    rw [Real.div_rpow hν0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, inv_inv]
  have h3 : (2 : ℝ) ^ (1 / 7 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 7 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : ν ^ (-(1 / 7) : ℝ) ≤ ν ^ (-(1 / 32) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hν (by norm_num)
  have h5 : 0 ≤ ν ^ (-(1 / 7) : ℝ) := by positivity
  calc ‖x‖ ^ (-(1 / 7) : ℝ) ≤ ν ^ (-(1 / 7) : ℝ) * 2 ^ (1 / 7 : ℝ) := h1.trans_eq h2
    _ ≤ ν ^ (-(1 / 32) : ℝ) * 2 := mul_le_mul h4 h3 (by positivity) (by positivity)
    _ = 2 * ν ^ (-(1 / 32) : ℝ) := by ring

/-- **The field `farXi` of `InnerComparisons`**, Part I, Section 6.4.8 (with the exponent `1/7`
of `ρ_{3,m}`): from `P.Spec`, the certificate bundle and the vorticity budgets of the modes, for
`γ ≤ 1/32`, under the bootstrap premise on `[0, t]`, at every point of the quadrant with
`|x| ≥ ν/2` and for `ρ = φ₂, φ_{g,2}`,
`ρ (|v_x| + |v̄_x|) (|ξ₁| + |∂ᵧθ̄₀|) ≤ K (δ + ν^{-γ})`. Beyond the active radius the last factor
vanishes (`IsBootstrapHistory.remainder_xi_eq_zero`); inside it
`ρ ≤ 64 (ρ_{3,m} + |x₀|^{-1/2} ψ₁)`, `(|v_x| + |v̄_x|) ρ_{3,m} (|ξ₁| + |∂ᵧθ̄₀|) ≲ ⟨x⟩^{-1/32}` and
`|x₀|^{-1/2} ψ₁ (|v_x| + |v̄_x|) (|ξ₁| + |∂ᵧθ̄₀|) ≲ |x|^{-1/7}` (`exists_velocity_far_le`,
`abs_remainder_xi_mul_farWeight_le`, `farWeight_ge`), both `O(ν^{-1/32})`. This bounds the terms
of the `η`-equation that contain `ξ₁` where the energy has only the far weights of `ξ₁`. -/
theorem exists_farXiComparison (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ x ∈ quadrant, ν / 2 ≤ ‖x‖ →
        ∀ ρ ∈ ({decayWeight 1, growWeight 1} : Set (ℝ^2 → ℝ)),
          ρ x * (|(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x| +
              |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y 1) x|) *
            (|(S.remainder t).xi x| + |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x|) ≤
          K * (δ + ν ^ (-γ)) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨A, H, ν₁, hA0, hH0, hν₁4, hvel⟩ := exists_velocity_far_le hP C hV hχ (ν₂ := ν₂)
  obtain ⟨Kθ, hKθ, hTb⟩ := exists_norm_iteratedFDeriv_truncatedTemperature_le hP hχ
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  have hg2 := growScale_pos 2
  set Eg := E / growScale 2 with hEg
  have hEg0 : 0 ≤ Eg := by positivity
  set p : ℝ := (growCoeff 2 1 : ℝ) with hp
  have hp0 : 0 < p := by norm_num [hp, growCoeff]
  set Qc := Eg + Kθ with hQc
  set Q7 := Eg / p + Kθ with hQ7
  have hQc0 : 0 ≤ Qc := by positivity
  have hQ70 : 0 ≤ Q7 := by positivity
  set K := 128 * (A * Qc + H * Q7) with hK
  refine ⟨K, ν₁, by positivity, by linarith, fun ν hν δ hδ S t ht x hx hxν ρ hρ ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hνγ : ν ^ (-(1 / 32) : ℝ) ≤ ν ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  have hνγ0 : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  set V := |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x| +
    |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y 1) x| with hVdef
  set Q := |(S.remainder t).xi x| + |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| with hQdef
  have hV0 : 0 ≤ V := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := by positivity
  by_cases hxR : S.activeRadius B t ≤ ‖x‖
  · -- beyond the active radius
    obtain ⟨h1, h2⟩ := ht.history.remainder_xi_eq_zero hP C hν0 ht.mem hx hxR
    have hQz : Q = 0 := by rw [hQdef, h1, h2]; simp
    rw [hQz, mul_zero]
    have : 0 ≤ δ + ν ^ (-γ) := by linarith
    positivity
  push Not at hxR
  obtain ⟨hVA, hVH⟩ := hvel ν hν δ hδ S t ht x hx hxν hxR
  -- the energy and the temperature
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
      ⟨ht.mem.1, le_rfl⟩).trans ht.energy_lt.le
  have hxo : x ∈ outerDomain ν := ⟨hx, hxν⟩
  have hξ : ∀ j, |(S.remainder t).xi x| * farWeight j x ≤ Eg := fun j ↦
    SplitHistory.abs_remainder_xi_mul_farWeight_le hEt j hxo
  obtain ⟨-, hT1, -⟩ := hTb ν hν1 x hx.2
  set r := ‖x‖ with hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hθ : |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| ≤ Kθ * (1 + r) ^ (-(2 / 3) : ℝ) := by
    have := norm_partialDeriv_le_norm_fderiv 1 (truncatedProfile P χ ν).2 x
    rw [Real.norm_eq_abs, ← norm_iteratedFDeriv_one] at this
    exact this.trans hT1
  have h1r : (1 : ℝ) ≤ 1 + r := by linarith
  have h1r0 : 0 < 1 + r := by linarith
  -- the far weight times the temperature factor
  have hfQ : ∀ j, farWeight j x * Q ≤ Qc := by
    intro j
    have hfw0 := farWeight_nonneg j x
    have e1 : farWeight j x * |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| ≤ Kθ := by
      have hr16 : (1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (-(2 / 3) : ℝ) ≤ 1 := by
        rw [← Real.rpow_add h1r0]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1r (by norm_num)
      calc farWeight j x * |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x|
          ≤ (1 + r) ^ (1 / 2 : ℝ) * (Kθ * (1 + r) ^ (-(2 / 3) : ℝ)) :=
            mul_le_mul (farWeight_le_rpow j x) hθ (abs_nonneg _) (by positivity)
        _ = Kθ * ((1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (-(2 / 3) : ℝ)) := by ring
        _ ≤ Kθ * 1 := mul_le_mul_of_nonneg_left hr16 hKθ
        _ = Kθ := mul_one Kθ
    have e2 := hξ j
    calc farWeight j x * Q = |(S.remainder t).xi x| * farWeight j x +
          farWeight j x * |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| := by
          rw [hQdef]; ring
      _ ≤ Eg + Kθ := add_le_add e2 e1
  -- the temperature factor alone
  have hQr : Q ≤ Q7 * r ^ (-(1 / 7) : ℝ) := by
    have hfar := farWeight_ge hr1 0
    have hr7 : 0 < r ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hr0 _
    have hpr : 0 < p * r ^ (1 / 7 : ℝ) := mul_pos hp0 hr7
    have hinv : r ^ (-(1 / 7) : ℝ) = (r ^ (1 / 7 : ℝ))⁻¹ := Real.rpow_neg hr0.le _
    have e1 : |(S.remainder t).xi x| ≤ Eg / p * r ^ (-(1 / 7) : ℝ) := by
      have h := hξ 0
      have h' : |(S.remainder t).xi x| * (p * r ^ (1 / 7 : ℝ)) ≤ Eg :=
        (mul_le_mul_of_nonneg_left hfar (abs_nonneg _)).trans h
      rw [hinv, ← div_eq_mul_inv, div_div, le_div_iff₀ hpr]
      exact h'
    have e2 : |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| ≤ Kθ * r ^ (-(1 / 7) : ℝ) := by
      refine hθ.trans (mul_le_mul_of_nonneg_left ?_ hKθ)
      calc (1 + r) ^ (-(2 / 3) : ℝ) ≤ (1 + r) ^ (-(1 / 7) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1r (by norm_num)
        _ ≤ r ^ (-(1 / 7) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by norm_num)
    calc Q = |(S.remainder t).xi x| + |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| := hQdef
      _ ≤ Eg / p * r ^ (-(1 / 7) : ℝ) + Kθ * r ^ (-(1 / 7) : ℝ) := add_le_add e1 e2
      _ = Q7 * r ^ (-(1 / 7) : ℝ) := by rw [hQ7]; ring
  -- the weight
  have haψ0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).le
  obtain ⟨hwd, hwg⟩ := decayWeight_one_le_farWeight hr1
  have hρw : ∃ j, ρ x ≤ 64 * (farWeight j x + |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) := by
    rcases hρ with rfl | hρ
    · refine ⟨0, hwd.trans ?_⟩
      have : 0 ≤ farWeight 0 x + |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x :=
        add_nonneg (farWeight_nonneg 0 x) haψ0
      linarith
    · rw [Set.mem_singleton_iff] at hρ
      subst hρ
      exact ⟨1, hwg⟩
  obtain ⟨j, hρj⟩ := hρw
  -- the decay factors
  have h32 := one_add_norm_rpow_le hν0 hxν
  have h7 := norm_rpow_neg_seventh_le hν1 hxν
  have hρ32 : 0 ≤ (1 + r) ^ (-(1 / 32) : ℝ) := by positivity
  have hr7 : 0 ≤ r ^ (-(1 / 7) : ℝ) := Real.rpow_nonneg hr0.le _
  have hVQ0 : 0 ≤ V * Q := mul_nonneg hV0 hQ0
  calc ρ x * V * Q = ρ x * (V * Q) := by ring
    _ ≤ 64 * (farWeight j x + |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) * (V * Q) :=
        mul_le_mul_of_nonneg_right hρj hVQ0
    _ = 64 * (V * (farWeight j x * Q) +
          (|x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * V) * Q) := by ring
    _ ≤ 64 * ((A * (1 + r) ^ (-(1 / 32) : ℝ)) * Qc + H * (Q7 * r ^ (-(1 / 7) : ℝ))) := by
        have t1 : V * (farWeight j x * Q) ≤ (A * (1 + r) ^ (-(1 / 32) : ℝ)) * Qc :=
          mul_le_mul hVA (hfQ j) (mul_nonneg (farWeight_nonneg j x) hQ0) (by positivity)
        have t2 : (|x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * V) * Q ≤
            H * (Q7 * r ^ (-(1 / 7) : ℝ)) := mul_le_mul hVH hQr hQ0 hH0
        exact mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by norm_num)
    _ ≤ 64 * ((A * (2 * ν ^ (-(1 / 32) : ℝ))) * Qc + H * (Q7 * (2 * ν ^ (-(1 / 32) : ℝ)))) := by
        gcongr
    _ = K * ν ^ (-(1 / 32) : ℝ) := by rw [hK]; ring
    _ ≤ K * ν ^ (-γ) := mul_le_mul_of_nonneg_left hνγ hK0
    _ ≤ K * (δ + ν ^ (-γ)) := mul_le_mul_of_nonneg_left (by linarith) hK0

end Euler.BoundaryBlowup
