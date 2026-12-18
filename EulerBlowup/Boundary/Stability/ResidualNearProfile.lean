/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualNearTools
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The profile near the origin: derivatives, factors and vorticity brackets

## Motivation

Near the origin the lower order part of the residual difference is a sum of products of the
velocity difference with derivatives of the Boussinesq profile. To which order do these
derivatives, and the brackets that remain after the jets are removed, vanish at the origin?
(step 4 of the Euler outline, the comparison of Part I, Section 6.4.5; question `bb-euler`)

## The idea

Near bounds of the profile factors of the residual comparison near the origin, from `P.Spec`:
the coordinate derivatives of `ω̄` (order `≤ 3`) and `θ̄` (order `≤ 4`, through the Lipschitz
fourth derivative) are bounded on `|x| ≤ 3/2` in the open upper half-plane
(`FrozenProfile.Spec.exists_near_bounds`), their parities in `x₀` are `-(-1)^{#₀ w}` and
`(-1)^{#₀ w}` (`FrozenProfile.Spec.parity_iteratedPartialDeriv`) and the vertical derivatives of
`θ̄` vanish on the axis. Hence:

* `FrozenProfile.Spec.exists_isNearBound_factors`: `∂ₓω̄`, `∂ₓ∂ₓθ̄` of order `-1/2`, `∂ᵧω̄`,
  `∂ₓθ̄`, `∂ₓ∂ᵧθ̄`, `∂ᵧ∂ₓθ̄`, `∂ᵧ∂ᵧθ̄` of order `1/2`, `∂ᵧθ̄` of order `3/2`;
* `FrozenProfile.Spec.exists_isNearBound_vorticityBrackets`: `ω̄ - x₀ ∂ₓω̄` of order `5/2` and
  `∂ᵧω̄ - ω̄_xy(0) x₀` of order `3/2` (the vorticity component of the strain range minus its jet).

A derivative with odd parity in `x₀` vanishes on the vertical axis, so the mean value theorem
along the horizontal segment from the axis gives it a factor `x₀`, and with it one more order.

## Main results

* `FrozenProfile.Spec.exists_isNearBound_factors`: the near bounds of the eight profile
  factors stated above (all profiles with `P.Spec`).
* `FrozenProfile.Spec.exists_isNearBound_vorticityBrackets`: the near bounds of the two
  vorticity brackets (all profiles with `P.Spec`).
* `FrozenProfile.Spec.exists_near_bounds`: the coordinate derivatives of `ω̄` of order at most
  `3` and of `θ̄` of order at most `4` are bounded on the open upper half-plane inside
  `|x| ≤ 3/2`; `FrozenProfile.Spec.exists_near_word_bounds` and
  `FrozenProfile.Spec.exists_near_word_facts`: the same with gradient bounds and with the
  factor `x₀` for the derivatives of odd parity (all profiles with `P.Spec`).
* `FrozenProfile.Spec.parity_iteratedPartialDeriv`, `FrozenProfile.Spec.iteratedPartialDeriv_axis`,
  `FrozenProfile.Spec.iteratedPartialDeriv_temperature_axis`: the parities of the derivatives
  and their vanishing on the vertical axis.
* `FrozenProfile.Spec.contDiffOn_upperHalfPlane`,
  `FrozenProfile.Spec.differentiableAt_iteratedPartialDeriv`,
  `FrozenProfile.Spec.partialDeriv_comm_temperature`,
  `FrozenProfile.Spec.partialDeriv_comm_vorticity`: regularity and commuting derivatives.

## Relations

The decay and the regularity of the profile are fields of `FrozenProfile.Spec`. The near
bounds `IsNearBound` are defined in `NearBounds.lean`, and the tools that turn value and
gradient bounds into near bounds are in `ResidualNearTools.lean`.

`ResidualNear.lean`, `FiniteRankNonlocalNear.lean` and `CouplingSource.lean` use the factors
and the brackets for the terms near the origin. `ResidualNearTemperature.lean` uses
`FrozenProfile.Spec.exists_near_word_facts` for the temperature brackets.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.5.
-/

@[expose] public noncomputable section

open PDE (iteratedPartialDeriv norm_iteratedPartialDeriv_le_norm_iteratedFDeriv
  partialDeriv_partialDeriv_comm_at partialDeriv_sub)

open PDE (norm_fderiv_le_sum_norm_partialDeriv partialDeriv_const)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The derivatives of the profile near the origin -/

section Profile

variable {P : FrozenProfile}

/-- The profile is `C⁴` on the open upper half-plane. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.contDiffOn_upperHalfPlane
    (hP : P.Spec) :
    ContDiffOn ℝ 4 P.vorticity upperHalfPlane ∧ ContDiffOn ℝ 4 P.temperature upperHalfPlane :=
  ⟨hP.vorticity_regular.contDiffOn.mono fun _ (hy : 0 < _) ↦ hy.le,
    hP.temperature_regular.contDiffOn.mono fun _ (hy : 0 < _) ↦ hy.le⟩

/-- The coordinate derivatives of the profile of order at most `3` are differentiable on the open
upper half-plane. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.differentiableAt_iteratedPartialDeriv
    (hP : P.Spec) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (w : List (Fin 2)) (hw : w.length ≤ 3) :
    DifferentiableAt ℝ (iteratedPartialDeriv w P.vorticity) x ∧
      DifferentiableAt ℝ (iteratedPartialDeriv w P.temperature) x := by
  obtain ⟨hω, hθ⟩ := hP.contDiffOn_upperHalfPlane
  have hn : ((w.length + 1 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (by omega : w.length + 1 ≤ 4)
  have h1 := PDE.contDiffOn_iteratedPartialDeriv isOpen_upperHalfPlane w (m := 1) (hω.of_le hn)
  have h2 := PDE.contDiffOn_iteratedPartialDeriv isOpen_upperHalfPlane w (m := 1) (hθ.of_le hn)
  exact ⟨((h1 x hx).contDiffAt (isOpen_upperHalfPlane.mem_nhds hx)).differentiableAt
      (by norm_num),
    ((h2 x hx).contDiffAt (isOpen_upperHalfPlane.mem_nhds hx)).differentiableAt (by norm_num)⟩

/-- **The derivatives of the profile are bounded near the origin**: the coordinate derivatives of
`ω̄` of order at most `3` and of `θ̄` of order at most `4` are at most `C` on the open upper
half-plane inside `|x| ≤ 3/2`. All near bounds of the profile factors start from this bound.
Proof: the decay of `P.Spec` for the orders it covers, and the Lipschitz fourth derivative of
`θ̄` for the order `4`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_near_bounds
    (hP : P.Spec) : ∃ C, 0 ≤ C ∧
    ∀ x : ℝ^2, 0 < x 1 → ‖x‖ ≤ 3 / 2 →
      (∀ w : List (Fin 2), w.length ≤ 3 → |iteratedPartialDeriv w P.vorticity x| ≤ C) ∧
      ∀ w : List (Fin 2), w.length ≤ 4 → |iteratedPartialDeriv w P.temperature x| ≤ C := by
  -- the decay of the derivatives of `ω̄` and `θ̄`, and the Lipschitz fourth derivative of `θ̄`
  obtain ⟨Cω, hω⟩ := hP.vorticity_decay
  obtain ⟨Cθ, hθ⟩ := hP.temperature_decay
  obtain ⟨K, hK⟩ := hP.temperature_regular.lipschitzOn
  set p₀ : ℝ^2 := EuclideanSpace.single 1 1 with hp₀
  have hp₀H : p₀ ∈ upperHalfPlane := by change 0 < p₀ 1; simp [hp₀]
  have hα := hP.farFieldExponent_mem
  set C₄ := ‖iteratedFDeriv ℝ 4 P.temperature p₀‖ + 3 * K
  refine ⟨3 * (max Cω 0 + max Cθ 0) + C₄, by positivity, fun x hx1 hx ↦ ?_⟩
  have hxH : x ∈ upperHalfPlane := hx1
  have hc := hP.contDiffOn_upperHalfPlane
  have hcω : ContDiffAt ℝ 4 P.vorticity x := hc.1.contDiffAt (isOpen_upperHalfPlane.mem_nhds hxH)
  have hcθ : ContDiffAt ℝ 4 P.temperature x :=
    hc.2.contDiffAt (isOpen_upperHalfPlane.mem_nhds hxH)
  have ht1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have ht3 : 1 + ‖x‖ ≤ 3 := by linarith
  have hpow : ∀ e : ℝ, e ≤ 1 → (1 + ‖x‖) ^ e ≤ 3 := fun e he ↦
    (Real.rpow_le_rpow_of_exponent_le ht1 he).trans (by rw [Real.rpow_one]; exact ht3)
  -- the fourth derivative of `θ̄` at `x` from its value at `(0, 1)` and the Lipschitz constant
  have hC₄ : ‖iteratedFDeriv ℝ 4 P.temperature x‖ ≤ C₄ := by
    have h := hK.norm_sub_le hxH hp₀H
    have hd : ‖x - p₀‖ ≤ 3 := by
      calc ‖x - p₀‖ ≤ ‖x‖ + ‖p₀‖ := norm_sub_le _ _
        _ ≤ 3 / 2 + 1 := by gcongr; simp [hp₀]
        _ ≤ 3 := by norm_num
    have hK0 : (0 : ℝ) ≤ K := K.val_nonneg
    calc ‖iteratedFDeriv ℝ 4 P.temperature x‖
        ≤ ‖iteratedFDeriv ℝ 4 P.temperature p₀‖ +
          ‖iteratedFDeriv ℝ 4 P.temperature x - iteratedFDeriv ℝ 4 P.temperature p₀‖ :=
          norm_le_insert' _ _
      _ ≤ ‖iteratedFDeriv ℝ 4 P.temperature p₀‖ + K * ‖x - p₀‖ := by gcongr
      _ ≤ C₄ := by have := mul_le_mul_of_nonneg_left hd hK0; linarith
  have hM : 3 * max Cω 0 ≤ 3 * (max Cω 0 + max Cθ 0) + C₄ := by
    have : 0 ≤ C₄ := by positivity
    nlinarith [le_max_right Cθ 0]
  have hM' : 3 * max Cθ 0 ≤ 3 * (max Cω 0 + max Cθ 0) + C₄ := by
    have : 0 ≤ C₄ := by positivity
    nlinarith [le_max_right Cω 0]
  have hM'' : C₄ ≤ 3 * (max Cω 0 + max Cθ 0) + C₄ := by
    nlinarith [le_max_right Cω 0, le_max_right Cθ 0]
  -- a coordinate derivative is at most the norm of the Fréchet derivative of the same order,
  -- and `⟨x⟩ ≤ 3` on the region
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have h1 := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv w
      (hcω.of_le (by exact_mod_cast (by omega : w.length ≤ 4)))
    have h2 := hω w.length hw x hxH
    rw [Real.norm_eq_abs] at h1
    calc _ ≤ ‖iteratedFDeriv ℝ w.length P.vorticity x‖ := h1
      _ ≤ Cω * (1 + ‖x‖) ^ (P.farFieldExponent - w.length) := h2
      _ ≤ max Cω 0 * 3 := by
          gcongr
          · exact le_max_left _ _
          · exact hpow _ (by linarith [hα.2, (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)])
      _ ≤ _ := by linarith
  · have h1 := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv w
      (hcθ.of_le (by exact_mod_cast hw))
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rcases (show w.length ≤ 3 ∨ w.length = 4 by omega) with h3 | h4
    · have h2 := hθ w.length h3 x hxH
      calc _ ≤ Cθ * (1 + ‖x‖) ^ (1 + 2 * P.farFieldExponent - w.length) := h2
        _ ≤ max Cθ 0 * 3 := by
            gcongr
            · exact le_max_left _ _
            · exact hpow _ (by linarith [hα.2, (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)])
        _ ≤ _ := by linarith
    · rw [h4]; exact hC₄.trans hM''

/-- The parities of the coordinate derivatives of the profile on the open upper half-plane:
`∂ʷω̄` and `∂ʷθ̄` have the parities `-(-1)^{#₀ w}` and `(-1)^{#₀ w}` in `x₀`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.parity_iteratedPartialDeriv
    (hP : P.Spec) (w : List (Fin 2))
    (hw : w.length ≤ 4) :
    PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (-1 * (-1) ^ w.count 0)
        (iteratedPartialDeriv w P.vorticity) ∧
      PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (1 * (-1) ^ w.count 0)
        (iteratedPartialDeriv w P.temperature) := by
  obtain ⟨hω, hθ⟩ := hP.contDiffOn_upperHalfPlane
  have hσ : ∀ x ∈ upperHalfPlane, PDE.Common.coordinateReflection 0 x ∈ upperHalfPlane :=
    fun x hx ↦ Boussinesq.coordinateReflection_mem_upperHalfPlane hx
  have hn : (w.length : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hw
  exact ⟨hP.oddVorticity.odd.iteratedPartialDeriv isOpen_upperHalfPlane hσ w (hω.of_le hn),
    hP.evenTemperature.even.iteratedPartialDeriv isOpen_upperHalfPlane hσ w (hθ.of_le hn)⟩

/-- A coordinate derivative of the profile with parity `-1` vanishes on the vertical axis. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.iteratedPartialDeriv_axis
    (hP : P.Spec) (w : List (Fin 2))
    (hw : w.length ≤ 4) {x : ℝ^2} (hx0 : x 0 = 0) (hx1 : 0 < x 1) :
    (Even (w.count 0) → iteratedPartialDeriv w P.vorticity x = 0) ∧
      (Odd (w.count 0) → iteratedPartialDeriv w P.temperature x = 0) := by
  obtain ⟨h1, h2⟩ := hP.parity_iteratedPartialDeriv w hw
  refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
  · rw [he.neg_one_pow, mul_one] at h1
    exact h1.eq_zero_of_apply_eq_zero hx1 hx0
  · rw [ho.neg_one_pow, mul_neg_one] at h2
    exact h2.eq_zero_of_apply_eq_zero hx1 hx0

/-- The derivatives of `θ̄` in the vertical direction vanish on the vertical axis. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.iteratedPartialDeriv_temperature_axis
    (hP : P.Spec) (k : ℕ)
    (hk : k ≤ 4) {x : ℝ^2} (hx0 : x 0 = 0) (hx1 : 0 < x 1) :
    iteratedPartialDeriv (List.replicate k 1) P.temperature x = 0 :=
  PDE.Common.iteratedPartialDeriv_replicate_eq_zero (i := 0) (j := 1) (by decide)
    isOpen_upperHalfPlane (hP.contDiffOn_upperHalfPlane.2.of_le (by exact_mod_cast hk))
    (fun y hy hy0 ↦ hP.evenTemperature.axis y hy hy0) x hx1 hx0

end Profile

/-! ### The profile factors -/

section Factors

variable {P : FrozenProfile}

/-- **Value and gradient bounds of the profile derivatives near the origin**: on
`{x₀ ≥ 0, x₁ > 0, |x| ≤ 3/2}` the coordinate derivatives of `ω̄` of order at most `2` and of `θ̄`
of order at most `3` are differentiable, at most `C`, with gradient at most `C`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_near_word_bounds
    (hP : P.Spec) : ∃ C, 0 ≤ C ∧ ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
      (∀ w : List (Fin 2), w.length ≤ 2 →
        DifferentiableAt ℝ (iteratedPartialDeriv w P.vorticity) x ∧
          |iteratedPartialDeriv w P.vorticity x| ≤ C ∧
          ‖fderiv ℝ (iteratedPartialDeriv w P.vorticity) x‖ ≤ C) ∧
      ∀ w : List (Fin 2), w.length ≤ 3 →
        DifferentiableAt ℝ (iteratedPartialDeriv w P.temperature) x ∧
          |iteratedPartialDeriv w P.temperature x| ≤ C ∧
          ‖fderiv ℝ (iteratedPartialDeriv w P.temperature) x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := hP.exists_near_bounds
  refine ⟨2 * C, by positivity, fun x _ hx1 hx ↦ ?_⟩
  obtain ⟨hω, hθ⟩ := hb x hx1 hx
  have hD : ∀ (f : ℝ^2 → ℝ) (w : List (Fin 2)),
      (∀ i : Fin 2, |iteratedPartialDeriv (i :: w) f x| ≤ C) →
        ‖fderiv ℝ (iteratedPartialDeriv w f) x‖ ≤ 2 * C := by
    intro f w h
    have := norm_fderiv_le_sum_norm_partialDeriv (iteratedPartialDeriv w f) x
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have h0 : |(∂[0] (iteratedPartialDeriv w f)) x| ≤ C := h 0
    have h1 : |(∂[1] (iteratedPartialDeriv w f)) x| ≤ C := h 1
    linarith
  refine ⟨fun w hw ↦ ⟨(hP.differentiableAt_iteratedPartialDeriv hx1 w (by omega)).1,
      (hω w (by omega)).trans (by linarith), hD _ w fun i ↦ hω (i :: w) (by simp; omega)⟩,
    fun w hw ↦ ⟨(hP.differentiableAt_iteratedPartialDeriv hx1 w hw).2,
      (hθ w (by omega)).trans (by linarith), hD _ w fun i ↦ hθ (i :: w) (by simp; omega)⟩⟩

/-- **The profile factors of the residual near the origin**: `∂ₓω̄`, `∂ₓ∂ₓθ̄` have near bounds of
order `-1/2`, `∂ᵧω̄`, `∂ₓθ̄`, `∂ₓ∂ᵧθ̄`, `∂ᵧ∂ₓθ̄`, `∂ᵧ∂ᵧθ̄` of order `1/2` (they vanish on the
vertical axis) and `∂ᵧθ̄` of order `3/2` (it and its gradient vanish on the axis). -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_isNearBound_factors
    (hP : P.Spec) : ∃ C, 0 ≤ C ∧
      IsNearBound (-(1 / 2)) C (∂[0] P.vorticity) ∧
      IsNearBound (1 / 2) C (∂[1] P.vorticity) ∧
      IsNearBound (1 / 2) C (∂[0] P.temperature) ∧
      IsNearBound (-(1 / 2)) C (∂[0] (∂[0] P.temperature)) ∧
      IsNearBound (3 / 2) C (∂[1] P.temperature) ∧
      IsNearBound (1 / 2) C (∂[0] (∂[1] P.temperature)) ∧
      IsNearBound (1 / 2) C (∂[1] (∂[0] P.temperature)) ∧
      IsNearBound (1 / 2) C (∂[1] (∂[1] P.temperature)) := by
  obtain ⟨C, hC, hb⟩ := hP.exists_near_word_bounds
  -- the generic classes
  have hbdd : ∀ (f : ℝ^2 → ℝ) (w : List (Fin 2)),
      (∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
        DifferentiableAt ℝ (iteratedPartialDeriv w f) x ∧
        |iteratedPartialDeriv w f x| ≤ C ∧ ‖fderiv ℝ (iteratedPartialDeriv w f) x‖ ≤ C) →
      IsNearBound (-(1 / 2)) (3 * C) (iteratedPartialDeriv w f) := fun f w h ↦
    IsNearBound.of_bounded hC (fun x h0 h1 h2 ↦ (h x h0 h1 h2).1)
      (fun x h0 h1 h2 ↦ (h x h0 h1 h2).2.1) (fun x h0 h1 h2 ↦ (h x h0 h1 h2).2.2)
  have haxis : ∀ (f : ℝ^2 → ℝ) (w : List (Fin 2)),
      (∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
        DifferentiableAt ℝ (iteratedPartialDeriv w f) x ∧
        |iteratedPartialDeriv w f x| ≤ C ∧ ‖fderiv ℝ (iteratedPartialDeriv w f) x‖ ≤ C) →
      (∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 → iteratedPartialDeriv w f x = 0) →
      IsNearBound (1 / 2) C (iteratedPartialDeriv w f) := by
    intro f w h ha
    have := IsNearBound.of_axis (p := 1 / 2) hC le_rfl (fun x h0 h1 h2 ↦ (h x h0 h1 h2).1)
      (fun x h0 h1 h2 ↦ by
        rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one]
        exact (h x h0 h1 h2).2.2) ha
    simpa using this
  have hω := fun w hw x h0 h1 h2 ↦ (hb x h0 h1 h2).1 w hw
  have hθ := fun w hw x h0 h1 h2 ↦ (hb x h0 h1 h2).2 w hw
  have ax := fun (w : List (Fin 2)) (hw : w.length ≤ 4) (x : ℝ^2) (h0 : x 0 = 0) (h1 : 0 < x 1) ↦
    hP.iteratedPartialDeriv_axis w hw h0 h1
  -- `∂ᵧθ̄` of order `3/2`
  have hθy : IsNearBound (3 / 2) (4 * C) (∂[1] P.temperature) := by
    have hax01 : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
        iteratedPartialDeriv [0, 1] P.temperature x = 0 := fun x h0 h1 _ ↦
      (ax [0, 1] (by simp) x h0 h1).2 (by decide)
    have hax11 : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
        iteratedPartialDeriv [1, 1] P.temperature x = 0 := fun x h0 h1 _ ↦
      hP.iteratedPartialDeriv_temperature_axis 2 (by norm_num) h0 h1
    have hax1 : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
        iteratedPartialDeriv [1] P.temperature x = 0 := fun x h0 h1 _ ↦
      hP.iteratedPartialDeriv_temperature_axis 1 (by norm_num) h0 h1
    have hgrad : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
        ‖fderiv ℝ (iteratedPartialDeriv [1] P.temperature) x‖ ≤
          2 * C * ‖x‖ ^ (3 / 2 - 1 / 2 : ℝ) := by
      intro x h0 h1 h2
      have hr := IsNearBound.norm_pos_of_pos h1
      have hx0r : x 0 ≤ ‖x‖ := by
        have := abs_apply_le_norm x 0; rwa [abs_of_nonneg h0] at this
      have e01 := abs_le_mul_pow_of_axis (m := 0) hC le_rfl
        (fun w h0 h1 h2 ↦ (hθ [0, 1] (by simp) w h0 h1 h2).1)
        (fun w h0 h1 h2 ↦ by
          rw [Real.rpow_zero, mul_one]; exact (hθ [0, 1] (by simp) w h0 h1 h2).2.2)
        hax01 h0 h1 h2
      have e11 := abs_le_mul_pow_of_axis (m := 0) hC le_rfl
        (fun w h0 h1 h2 ↦ (hθ [1, 1] (by simp) w h0 h1 h2).1)
        (fun w h0 h1 h2 ↦ by
          rw [Real.rpow_zero, mul_one]; exact (hθ [1, 1] (by simp) w h0 h1 h2).2.2)
        hax11 h0 h1 h2
      rw [Real.rpow_zero, mul_one] at e01 e11
      have hs := norm_fderiv_le_sum_norm_partialDeriv (iteratedPartialDeriv [1] P.temperature) x
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at hs
      have q0 : |(∂[0] (iteratedPartialDeriv [1] P.temperature)) x| ≤ C * x 0 := e01
      have q1 : |(∂[1] (iteratedPartialDeriv [1] P.temperature)) x| ≤ C * x 0 := e11
      rw [show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      nlinarith
    have h := IsNearBound.of_axis (p := 3 / 2) (by positivity) (by norm_num)
      (fun x h0 h1 h2 ↦ (hθ [1] (by simp) x h0 h1 h2).1) hgrad hax1
    have e : (2 : ℝ) ^ |(3 / 2 : ℝ) - 1 / 2| * (2 * C) = 4 * C := by
      rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, abs_one, Real.rpow_one]; ring
    rw [e] at h
    exact h
  refine ⟨4 * C, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hbdd _ [0] (hω [0] (by simp))).mono (by linarith)
  · exact (haxis _ [1] (hω [1] (by simp)) fun x h0 h1 _ ↦
      (ax [1] (by simp) x h0 h1).1 (by decide)).mono (by linarith)
  · exact (haxis _ [0] (hθ [0] (by simp)) fun x h0 h1 _ ↦
      (ax [0] (by simp) x h0 h1).2 (by decide)).mono (by linarith)
  · exact (hbdd _ [0, 0] (hθ [0, 0] (by simp))).mono (by linarith)
  · exact hθy
  · exact (haxis _ [0, 1] (hθ [0, 1] (by simp)) fun x h0 h1 _ ↦
      (ax [0, 1] (by simp) x h0 h1).2 (by decide)).mono (by linarith)
  · exact (haxis _ [1, 0] (hθ [1, 0] (by simp)) fun x h0 h1 _ ↦
      (ax [1, 0] (by simp) x h0 h1).2 (by decide)).mono (by linarith)
  · exact (haxis _ [1, 1] (hθ [1, 1] (by simp)) fun x h0 h1 _ ↦
      hP.iteratedPartialDeriv_temperature_axis 2 (by norm_num) h0 h1).mono (by linarith)

end Factors
/-! ### The profile brackets -/

section Brackets

variable {P : FrozenProfile}

/-- **The bounds of the profile derivatives used by the brackets**: on
`{x₀ ≥ 0, x₁ > 0, |x| ≤ 3/2}` the coordinate derivatives of `ω̄` of order at most `3` and of `θ̄`
of order at most `4` are at most `C`; those of order at most `2` (resp. `3`) are differentiable
with gradient at most `C`, and those with parity `-1` are at most `C x₀`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_near_word_facts
    (hP : P.Spec) : ∃ C, 0 ≤ C ∧ ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
      (∀ w : List (Fin 2), w.length ≤ 3 → |iteratedPartialDeriv w P.vorticity x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 4 → |iteratedPartialDeriv w P.temperature x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 →
        DifferentiableAt ℝ (iteratedPartialDeriv w P.vorticity) x ∧
          ‖fderiv ℝ (iteratedPartialDeriv w P.vorticity) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 →
        DifferentiableAt ℝ (iteratedPartialDeriv w P.temperature) x ∧
          ‖fderiv ℝ (iteratedPartialDeriv w P.temperature) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 → Even (w.count 0) →
        |iteratedPartialDeriv w P.vorticity x| ≤ C * x 0) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 → Odd (w.count 0) →
        |iteratedPartialDeriv w P.temperature x| ≤ C * x 0) ∧
      (∀ k ≤ 3, |iteratedPartialDeriv (List.replicate k 1) P.temperature x| ≤ C * x 0) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := hP.exists_near_bounds
  obtain ⟨C₂, hC₂, hb₂⟩ := hP.exists_near_word_bounds
  set C := C₁ + C₂ with hC
  have h1 : C₁ ≤ C := by linarith
  have h2 : C₂ ≤ C := by linarith
  refine ⟨C, by positivity, fun x hx0 hx1 hx ↦ ⟨fun w hw ↦ ((hb₁ x hx1 hx).1 w hw).trans h1,
    fun w hw ↦ ((hb₁ x hx1 hx).2 w hw).trans h1,
    fun w hw ↦ ⟨((hb₂ x hx0 hx1 hx).1 w hw).1, ((hb₂ x hx0 hx1 hx).1 w hw).2.2.trans h2⟩,
    fun w hw ↦ ⟨((hb₂ x hx0 hx1 hx).2 w hw).1, ((hb₂ x hx0 hx1 hx).2 w hw).2.2.trans h2⟩,
    fun w hw he ↦ ?_, fun w hw ho ↦ ?_, fun k hk ↦ ?_⟩⟩
  · have := abs_le_mul_pow_of_axis (K := C) (m := 0) (by positivity) le_rfl
      (fun y a0 a1 a2 ↦ ((hb₂ y a0 a1 a2).1 w hw).1)
      (fun y a0 a1 a2 ↦ by
        rw [Real.rpow_zero, mul_one]; exact ((hb₂ y a0 a1 a2).1 w hw).2.2.trans h2)
      (fun y a0 a1 _ ↦ (hP.iteratedPartialDeriv_axis w (by omega) a0 a1).1 he) hx0 hx1 hx
    rwa [Real.rpow_zero, mul_one] at this
  · have := abs_le_mul_pow_of_axis (K := C) (m := 0) (by positivity) le_rfl
      (fun y a0 a1 a2 ↦ ((hb₂ y a0 a1 a2).2 w hw).1)
      (fun y a0 a1 a2 ↦ by
        rw [Real.rpow_zero, mul_one]; exact ((hb₂ y a0 a1 a2).2 w hw).2.2.trans h2)
      (fun y a0 a1 _ ↦ (hP.iteratedPartialDeriv_axis w (by omega) a0 a1).2 ho) hx0 hx1 hx
    rwa [Real.rpow_zero, mul_one] at this
  · have hw : (List.replicate k (1 : Fin 2)).length ≤ 3 := by simpa using hk
    have := abs_le_mul_pow_of_axis (K := C) (m := 0) (by positivity) le_rfl
      (fun y a0 a1 a2 ↦ ((hb₂ y a0 a1 a2).2 _ hw).1)
      (fun y a0 a1 a2 ↦ by
        rw [Real.rpow_zero, mul_one]; exact ((hb₂ y a0 a1 a2).2 _ hw).2.2.trans h2)
      (fun y a0 a1 _ ↦ hP.iteratedPartialDeriv_temperature_axis k (by omega) a0 a1) hx0 hx1 hx
    rwa [Real.rpow_zero, mul_one] at this

/-- The mixed partial derivatives of the profile commute on the open upper half-plane, to order
`4`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.partialDeriv_comm_temperature
    (hP : P.Spec) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (w : List (Fin 2)) (hw : w.length ≤ 2) :
    iteratedPartialDeriv (0 :: 1 :: w) P.temperature x =
      iteratedPartialDeriv (1 :: 0 :: w) P.temperature x := by
  have hc := hP.contDiffOn_upperHalfPlane.2
  have hn : ((w.length + 2 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (by omega : w.length + 2 ≤ 4)
  have h2 := PDE.contDiffOn_iteratedPartialDeriv isOpen_upperHalfPlane w (m := 2) (hc.of_le hn)
  exact partialDeriv_partialDeriv_comm_at 0 1
    ((h2 x hx).contDiffAt (isOpen_upperHalfPlane.mem_nhds hx))

/-- The mixed partial derivatives of the vorticity commute on the open upper half-plane, to order
`3`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.partialDeriv_comm_vorticity
    (hP : P.Spec) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (w : List (Fin 2)) (hw : w.length ≤ 2) :
    iteratedPartialDeriv (0 :: 1 :: w) P.vorticity x =
      iteratedPartialDeriv (1 :: 0 :: w) P.vorticity x := by
  have hc := hP.contDiffOn_upperHalfPlane.1
  have hn : ((w.length + 2 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (by omega : w.length + 2 ≤ 4)
  have h2 := PDE.contDiffOn_iteratedPartialDeriv isOpen_upperHalfPlane w (m := 2) (hc.of_le hn)
  exact partialDeriv_partialDeriv_comm_at 0 1
    ((h2 x hx).contDiffAt (isOpen_upperHalfPlane.mem_nhds hx))

end Brackets

/-! ### The vorticity brackets -/

section VorticityBrackets

variable {P : FrozenProfile}

/-- **The vorticity brackets of the residual near the origin**: `ω̄ - x₀ ∂ₓω̄` has near bounds of
order `5/2` and `∂ᵧω̄ - ω̄_xy(0) x₀` of order `3/2` (both vanish on the vertical axis; their
gradients are `O(|x|²)` and `O(|x|)` by the parities of `∂ʷω̄`). -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_isNearBound_vorticityBrackets
    (hP : P.Spec) : ∃ C, 0 ≤ C ∧
      IsNearBound (5 / 2) C (fun y ↦ P.vorticity y - y 0 * (∂[0] P.vorticity) y) ∧
      IsNearBound (3 / 2) C
        (fun y ↦ (∂[1] P.vorticity) y - y 0 * mixedDerivAtOrigin P.vorticity) := by
  obtain ⟨C, hC, hf⟩ := hP.exists_near_word_facts
  -- `∂ᵧω̄ - x₀ ∂ᵧ∂ₓω̄` is `O(|x| x₀)`
  have haux : ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |(∂[1] P.vorticity) y - y 0 * (∂[1] (∂[0] P.vorticity)) y| ≤
        3 * C * ‖y‖ ^ (1 : ℝ) * y 0 := by
    intro y a0 a1 a2
    refine abs_le_mul_of_axis_of_partialDeriv (g := fun z ↦ (∂[1] P.vorticity) z -
      z 0 * (∂[1] (∂[0] P.vorticity)) z) (by positivity) zero_le_one (fun z b0 b1 b2 ↦ ?_)
      (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 _ ↦ ?_) a0 a1 a2
    · obtain ⟨-, -, hdω, -⟩ := hf z b0 b1 b2
      exact (hdω [1] (by simp)).1.sub ((differentiableAt_apply_coord 0 z).fun_mul
        (hdω [1, 0] (by simp)).1)
    · obtain ⟨hω3, -, hdω, -, hωax, -⟩ := hf z b0 b1 b2
      have d1 : DifferentiableAt ℝ (∂[1] P.vorticity) z := (hdω [1] (by simp)).1
      have d10 : DifferentiableAt ℝ (∂[1] (∂[0] P.vorticity)) z := (hdω [1, 0] (by simp)).1
      have e0 : (∂[0] fun z ↦ (∂[1] P.vorticity) z - z 0 * (∂[1] (∂[0] P.vorticity)) z) z =
          (∂[0] (∂[1] P.vorticity)) z - ((∂[1] (∂[0] P.vorticity)) z +
            z 0 * (∂[0] (∂[1] (∂[0] P.vorticity))) z) := by
        rw [partialDeriv_sub d1 ((differentiableAt_apply_coord 0 z).fun_mul d10),
          partialDeriv_coord_mul_same d10]
      have e1 : (∂[1] fun z ↦ (∂[1] P.vorticity) z - z 0 * (∂[1] (∂[0] P.vorticity)) z) z =
          (∂[1] (∂[1] P.vorticity)) z - z 0 * (∂[1] (∂[1] (∂[0] P.vorticity))) z := by
        rw [partialDeriv_sub d1 ((differentiableAt_apply_coord 0 z).fun_mul d10),
          partialDeriv_coord_mul_ne d10 (by decide)]
      have hcomm : (∂[0] (∂[1] P.vorticity)) z = (∂[1] (∂[0] P.vorticity)) z :=
        hP.partialDeriv_comm_vorticity (x := z) b1 [] (by simp)
      have t010 : |(∂[0] (∂[1] (∂[0] P.vorticity))) z| ≤ C := hω3 [0, 1, 0] (by simp)
      have t110 : |(∂[1] (∂[1] (∂[0] P.vorticity))) z| ≤ C := hω3 [1, 1, 0] (by simp)
      have t11 : |(∂[1] (∂[1] P.vorticity)) z| ≤ C * z 0 := hωax [1, 1] (by simp) (by decide)
      rw [e0, e1, hcomm, Real.rpow_one]
      have hz0 := apply_le_norm_of_nonneg (j := 0) b0
      have q0 : |(∂[1] (∂[0] P.vorticity)) z - ((∂[1] (∂[0] P.vorticity)) z +
          z 0 * (∂[0] (∂[1] (∂[0] P.vorticity))) z)| ≤ z 0 * C := by
        rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg b0]; gcongr
      have q1 : |(∂[1] (∂[1] P.vorticity)) z - z 0 * (∂[1] (∂[1] (∂[0] P.vorticity))) z| ≤
          C * z 0 + z 0 * C := by
        refine (abs_sub _ _).trans (add_le_add t11 ?_)
        rw [abs_mul, abs_of_nonneg b0]; gcongr
      nlinarith
    · rw [b0, zero_mul, sub_zero]
      exact (hP.iteratedPartialDeriv_axis [1] (by simp) b0 b1).1 (by decide)
  refine ⟨2 ^ |(5 / 2 : ℝ) - 1 / 2| * (4 * C) + 2 ^ |(3 / 2 : ℝ) - 1 / 2| * (2 * C),
    by positivity, ?_, ?_⟩
  · -- `ω̄ - x₀ ∂ₓω̄`
    refine (IsNearBound.of_axis_of_partialDeriv (K := 4 * C) (by positivity)
      (by norm_num) (fun y a0 a1 a2 ↦ ?_)
      (fun y a0 a1 a2 ↦ ?_) (fun y a0 a1 _ ↦ ?_)).mono (by
        have : 0 ≤ 2 ^ |(3 / 2 : ℝ) - 1 / 2| * (2 * C) := by positivity
        linarith)
    · obtain ⟨-, -, hdω, -⟩ := hf y a0 a1 a2
      exact (hdω [] (by simp)).1.sub
        ((differentiableAt_apply_coord 0 y).fun_mul (hdω [0] (by simp)).1)
    · obtain ⟨-, -, hdω, -, hωax, -⟩ := hf y a0 a1 a2
      have d : DifferentiableAt ℝ P.vorticity y := (hdω [] (by simp)).1
      have d0 : DifferentiableAt ℝ (∂[0] P.vorticity) y := (hdω [0] (by simp)).1
      have e0 : (∂[0] fun y ↦ P.vorticity y - y 0 * (∂[0] P.vorticity) y) y =
          (∂[0] P.vorticity) y - ((∂[0] P.vorticity) y + y 0 * (∂[0] (∂[0] P.vorticity)) y) := by
        rw [partialDeriv_sub d ((differentiableAt_apply_coord 0 y).fun_mul d0),
          partialDeriv_coord_mul_same d0]
      have e1 : (∂[1] fun y ↦ P.vorticity y - y 0 * (∂[0] P.vorticity) y) y =
          (∂[1] P.vorticity) y - y 0 * (∂[1] (∂[0] P.vorticity)) y := by
        rw [partialDeriv_sub d ((differentiableAt_apply_coord 0 y).fun_mul d0),
          partialDeriv_coord_mul_ne d0 (by decide)]
      have t00 : |(∂[0] (∂[0] P.vorticity)) y| ≤ C * y 0 := hωax [0, 0] (by simp) (by decide)
      have hy0 := apply_le_norm_of_nonneg (j := 0) a0
      have h1 := haux y a0 a1 a2
      rw [Real.rpow_one] at h1
      rw [e0, e1, show (5 / 2 : ℝ) - 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have q0 : |(∂[0] P.vorticity) y - ((∂[0] P.vorticity) y +
          y 0 * (∂[0] (∂[0] P.vorticity)) y)| ≤ y 0 * (C * y 0) := by
        rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg a0]; gcongr
      have k1 : y 0 * (C * y 0) ≤ C * ‖y‖ ^ 2 := by
        have := mul_le_mul hy0 hy0 a0 (norm_nonneg y)
        nlinarith
      have k2 : 3 * C * ‖y‖ * y 0 ≤ 3 * C * ‖y‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy0 (by positivity : (0 : ℝ) ≤ 3 * C * ‖y‖)
        nlinarith
      linarith
    · rw [a0, zero_mul, sub_zero]
      exact (hP.iteratedPartialDeriv_axis [] (by simp) a0 a1).1 (by decide)
  · -- `∂ᵧω̄ - x₀ ω̄_xy(0)`
    refine (IsNearBound.of_axis_of_partialDeriv (K := 2 * C) (by positivity)
      (by norm_num) (fun y a0 a1 a2 ↦ ?_)
      (fun y a0 a1 a2 ↦ ?_) (fun y a0 a1 _ ↦ ?_)).mono (by
        have : 0 ≤ 2 ^ |(5 / 2 : ℝ) - 1 / 2| * (4 * C) := by positivity
        linarith)
    · obtain ⟨-, -, hdω, -⟩ := hf y a0 a1 a2
      exact (hdω [1] (by simp)).1.sub ((differentiableAt_apply_coord 0 y).fun_mul
        (differentiableAt_const _))
    · obtain ⟨-, -, hdω, -, hωax, -⟩ := hf y a0 a1 a2
      have d1 : DifferentiableAt ℝ (∂[1] P.vorticity) y := (hdω [1] (by simp)).1
      have dc : DifferentiableAt ℝ (fun _ : ℝ^2 ↦ mixedDerivAtOrigin P.vorticity) y :=
        differentiableAt_const _
      have e0 : (∂[0] fun y ↦ (∂[1] P.vorticity) y - y 0 * mixedDerivAtOrigin P.vorticity) y =
          (∂[0] (∂[1] P.vorticity)) y - mixedDerivAtOrigin P.vorticity := by
        rw [partialDeriv_sub d1 ((differentiableAt_apply_coord 0 y).fun_mul dc),
          partialDeriv_coord_mul_same dc, partialDeriv_const, mul_zero, add_zero]
      have e1 : (∂[1] fun y ↦ (∂[1] P.vorticity) y - y 0 * mixedDerivAtOrigin P.vorticity) y =
          (∂[1] (∂[1] P.vorticity)) y := by
        rw [partialDeriv_sub d1 ((differentiableAt_apply_coord 0 y).fun_mul dc),
          partialDeriv_coord_mul_ne dc (by decide), partialDeriv_const, mul_zero, sub_zero]
      have t01 := abs_sub_le_of_tendsto (g := ∂[0] (∂[1] P.vorticity)) (K := C)
        (fun z b0 b1 b2 ↦ ((hf z b0 b1 b2).2.2.1 [0, 1] (by simp)).1)
        (fun z b0 b1 b2 ↦ ((hf z b0 b1 b2).2.2.1 [0, 1] (by simp)).2)
        hP.tendsto_mixedDeriv_vorticity a0 a1 a2
      have t11 : |(∂[1] (∂[1] P.vorticity)) y| ≤ C * y 0 := hωax [1, 1] (by simp) (by decide)
      have hy0 := apply_le_norm_of_nonneg (j := 0) a0
      rw [e0, e1, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one]
      nlinarith
    · rw [a0, zero_mul, sub_zero]
      exact (hP.iteratedPartialDeriv_axis [1] (by simp) a0 a1).1 (by decide)

end VorticityBrackets

end Euler.BoundaryBlowup
