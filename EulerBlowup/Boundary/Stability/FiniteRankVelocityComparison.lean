/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankNearOrigin
import PDE.FDeriv.PartialDeriv.OpenSet
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The velocity comparison on the finite-rank part (the field `finiteRankVelocity`)

## Motivation

In the equations of `W₁` the finite-rank part `Ŵ₂` is transported and stretched by the velocity
of the perturbation: the 3D velocity for Euler, the planar velocity in the Boussinesq estimate.
How large is the difference of the two terms in the weights of the one-point components of the
energy, which are singular at the origin? (step 4 of the Euler outline, the nonlinear terms of
`Ŵ₂` in the comparison of Part I, Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The one-point forcing of the Euler split contains the jet-corrected difference
`velocityTermDifference c φ ψ Ŵ₂` of the 3D and the planar velocity terms on the finite-rank part
(`ForcingComparison.lean`; Chen and Hou, Part I, Section 6.4.9). With `Δu = u_E(φ) - ∇^⊥ψ` and
`s = c_ω,E - c_ω,2D` its components are

* `T_ω = -Δu·∇ω̂₂ + s ω̂₂ - s D²₀Ŵ₂(0) f_{χ,1}`,
* `T_η = -Δu·∇η̂₂ + (2s - ∂₀Δu₀) η̂₂ - ∂₀Δu₁ ξ̂₂ - s D²₁Ŵ₂(0) f_{χ,2}`,
* `T_ξ = -Δu·∇ξ̂₂ + (2s - ∂₁Δu₁) ξ̂₂ - ∂₁Δu₀ η̂₂ - s D²₂Ŵ₂(0) f_{χ,3}`

(`velocityTermDifference_omega_eq`, `velocityTermDifference_eta_eq`,
`velocityTermDifference_xi_eq`; only the planar velocity is divergence free). The weights of
`E_{4,m}` are of size `|x₀|^{-1/2} |x|^{-5/2}` near the origin, so the forcing must be
`O(σ x₀ |x|²)` there, with `σ = δ + ν^{-γ}`. A first-order closeness of the velocities
(`IsVelocityClose`) is one power of `|x|` short of this. What suffices is the closeness of `Δu`
to the strain field `s (x₀, -x₁)` to second order, `IsVelocityStrainClose`:
`|Δu₀ - s x₀| ≤ ε x₀ |x|`, `|Δu₁ + s x₁| ≤ ε |x|²` and `|∇Δu - s diag(1, -1)| ≤ ε |x|`. Then, with
`Ŵ₂ = D²Ŵ₂(0) q + h` (`PerturbationState.jetRemainder`), the strain parts of the three
components are `s` times `D²Ŵ₂(0) (q - f_χ) + O(x₀ |x|²)`, and the remaining terms are
`O(ε x₀ |x|²)` (`abs_velocityTermDifference_component_le`): the quadratic jets of `Ŵ₂` cancel
against the ranges of the nonlinear modes, and what is left is of third order.

`InnerComparisons.exists_finiteRankVelocity` proves the field from the comparisons of
`InnerComparisons` (the strain and the first-order closeness `perturbationVelocity` away from
the origin) and the second-order closeness near the origin, which is its hypothesis: the
expansion of the 3D velocity of the whole perturbation against the planar velocity near the wall
point, with `ε = K₀ σ` (Part I, Section 6.4.9). Beyond the box of the modes the difference
vanishes (`velocityTermDifference_duhamelSum_component_eq_zero`). Inside `finiteRankRadius B`
the velocities are second-order close to the strain at every point: within `r₀` of the origin
by the hypothesis, and at distance at least `r₀` by the first-order closeness and the bound of
the strain, with the constant `2 K σ / r₀` (`IsVelocityClose.isVelocityStrainClose`). The
cancellation then gives `O(σ x₀ |x|²)`, and the weights absorb `x₀ |x|²`.

`InnerComparisons.exists_finiteRankVelocity_of_parts` splits that hypothesis along
`W = W₁ + Ŵ₂`: the velocities and the strains are additive at a comparison point
(`IsVelocityStrainClose.add`, `IsComparisonPoint.isVelocityStrainClose`), so it suffices that the
part of `ω₁` (the stream `φ₁` and the half-plane stream `ψ - ψ₂`) and the part of `ω̂₂` (the stream
`φ - φ₁` and the mode stream `ψ₂`) are each second-order close to their own strain.

`exists_finiteRankVelocityAxis` gives the axis form (the field `finiteRankVelocityAxis`) from
the decaying-weight form at the vorticity component: inside `finiteRankRadius B` the axis weight
is at most a multiple of `φ₁` (`exists_axisWeight_le_mul_decayWeight`).

## Main results

* `IsVelocityStrainClose`: the definition of the second-order closeness of two velocity fields
  to the strain field `s (x₀, -x₁)` at a point (all velocity fields). It is monotone in `ε`
  (`IsVelocityStrainClose.mono`) and additive (`IsVelocityStrainClose.add`), and first-order
  closeness gives it at distance at least `r₀` from the origin
  (`IsVelocityClose.isVelocityStrainClose`).
* `SplitHistory.IsComparisonPoint.isVelocityStrainClose`: at a comparison point the 3D velocity
  of `φ` and the planar velocity of `ψ` are second-order close to their strain with `ε₁ + ε₂`
  if the part of `ω₁` is with `ε₁` and the part of `ω̂₂` with `ε₂` (all split histories and
  comparison points).
* `velocityTermDifference_omega_eq`, `velocityTermDifference_eta_eq`,
  `velocityTermDifference_xi_eq`: the three components of the velocity-term difference on the
  open upper half-plane (all states and streams; for `ξ` the stream is `C²` at the point).
* `abs_velocityTermDifference_component_le`: the cancellation of the quadratic jets. At a point
  of the quadrant where the velocities are second-order close to the strain with `E`, with
  `|s| ≤ S` and the near-origin bounds of the state and of the nonlinear ranges with `K₁`, every
  component is at most `(S (K₁² + 5 K₁) + 4 E K₁) x₀ |x|²` (all states with these bounds and
  all streams).
* `InnerComparisons.exists_finiteRankVelocity`: the field `finiteRankVelocity` of
  `OnePointComparisons` from `InnerComparisons` and the second-order closeness of the velocities
  of the perturbation near the origin. There are `K'` and `ν₁'` such that for `ν ≥ ν₁'`,
  `δ ≤ ν₁'⁻¹` and every time of the bootstrap premise the difference on `Ŵ₂` is at most `K' σ`
  in the decaying and the growing weights on the inner domains (all profiles with `P.Spec`, all
  data and budgets with the bundle, all bootstrap histories; the constants exist and are chosen
  before `ν`, `δ`, the history and the time).
* `InnerComparisons.exists_finiteRankVelocity_of_parts`: the same conclusion from the
  second-order closeness of the two parts of the perturbation (the same scope).
* `exists_finiteRankVelocityAxis`: the axis form, the field `finiteRankVelocityAxis`, from the
  bound of the vorticity component in the weight `φ₁` (all data and budgets with the bundle, all
  bootstrap histories; the constant exists and the threshold is kept), by
  `exists_axisWeight_le_mul_decayWeight`: `φ₄ ≤ A φ₁` on the quadrant inside a radius `R` (all
  `R ≥ 0`).

## Relations

The difference `velocityTermDifference` and the comparison points
`SplitHistory.IsComparisonPoint` are defined in `ForcingComparison.lean`, the structures
`InnerComparisons` and `IsVelocityClose` in `InnerComparisons.lean`. The bounds of `Ŵ₂` near the
origin are `SplitHistory.exists_finiteRankPart_jet_le` (`FiniteRankNearOrigin.lean`), those of
the nonlinear ranges are `exists_abs_nonlinearRange_sub_jetMonomial_le`
(`BoussinesqBlowup/Boundary/FiniteRank/ProfileTaylor.lean`). The vanishing beyond
`finiteRankRadius B` is `velocityTermDifference_duhamelSum_component_eq_zero`
(`VelocityTermSupport.lean`). The weights near the origin are `exists_decayWeight_le`,
`exists_growWeight_le` and `mul_abs_le_of_abs_le`
(`BoussinesqBlowup/Boundary/Analysis/EnergyContinuity.lean`).

`InnerComparisons.exists_finiteRankVelocity_of_parts` is a corollary of
`InnerComparisons.exists_finiteRankVelocity`, which no other module uses. Its two hypotheses are
proved in `FiniteRankVelocityStrain.lean` (`exists_isVelocityStrainClose_remainder`,
`exists_isVelocityStrainClose_finiteRankPart`). `exists_onePointComparisons` (`InnerInputs.lean`)
applies it and `exists_finiteRankVelocityAxis` for the fields `finiteRankVelocity` and
`finiteRankVelocityAxis` of `OnePointComparisons`, and
`InnerComparisons.exists_strainForcingComparison` (`StrainForcingComparison.lean`) applies it
for the strain pairings. `abs_velocityTermDifference_component_le` and
`SplitHistory.IsComparisonPoint.isVelocityStrainClose` are used again in
`FiniteRankVelocityNear.lean` for the Hölder form, and the three component formulas in
`VelocityTermIncrement.lean`. No other module uses `exists_axisWeight_le_mul_decayWeight`,
`IsVelocityClose.isVelocityStrainClose`, `IsVelocityStrainClose.add` or
`IsVelocityStrainClose.congr_right`.

## What stays open

The second-order closeness of the velocities near the origin is a hypothesis of
`InnerComparisons.exists_finiteRankVelocity` and, for the two parts of the perturbation, of
`InnerComparisons.exists_finiteRankVelocity_of_parts`; `FiniteRankVelocityStrain.lean` proves it
for the two parts. The comparisons `InnerComparisons` are a hypothesis here and a theorem of
`InnerInputs.lean` (`exists_innerComparisons`). `P.Spec` and the bundle `Certificates P D B` are
hypotheses. The constants `K'` and `ν₁'` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.89)-(6.92), Section 6.4.9.
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common IncompressibleFlow
open scoped Topology

set_option linter.missingDocs true

/-! ### Second-order closeness to a strain field -/

/-- **Two velocity fields differ by the strain field `s (x₀, -x₁)` to second order at `x`**:
`|u₀ - w₀ - s x₀| ≤ ε x₀ |x|`, `|u₁ - w₁ + s x₁| ≤ ε |x|²` and the first derivatives of the
difference are within `ε |x|` of `s diag(1, -1)`. This is the closeness of the 3D and the planar
velocity that the cancellation of the quadratic jets of `Ŵ₂` needs near the origin
(`abs_velocityTermDifference_component_le`). -/
structure IsVelocityStrainClose (u w : ℝ^2 → ℝ^2) (s ε : ℝ) (x : ℝ^2) : Prop where
  /-- The horizontal component. -/
  horizontal : |u x 0 - w x 0 - s * x 0| ≤ ε * (x 0 * ‖x‖)
  /-- The vertical component. -/
  vertical : |u x 1 - w x 1 + s * x 1| ≤ ε * ‖x‖ ^ 2
  /-- `∂₀` of the horizontal component. -/
  deriv_zero_zero : |(∂[0] fun y ↦ u y 0) x - (∂[0] fun y ↦ w y 0) x - s| ≤ ε * ‖x‖
  /-- `∂₀` of the vertical component. -/
  deriv_zero_one : |(∂[0] fun y ↦ u y 1) x - (∂[0] fun y ↦ w y 1) x| ≤ ε * ‖x‖
  /-- `∂₁` of the horizontal component. -/
  deriv_one_zero : |(∂[1] fun y ↦ u y 0) x - (∂[1] fun y ↦ w y 0) x| ≤ ε * ‖x‖
  /-- `∂₁` of the vertical component. -/
  deriv_one_one : |(∂[1] fun y ↦ u y 1) x - (∂[1] fun y ↦ w y 1) x + s| ≤ ε * ‖x‖

/-- `IsVelocityStrainClose` is monotone in `ε` at points of the closed quadrant. -/
theorem IsVelocityStrainClose.mono {u w : ℝ^2 → ℝ^2} {s ε ε' : ℝ} {x : ℝ^2}
    (h : IsVelocityStrainClose u w s ε x) (hε : ε ≤ ε') (hx0 : 0 ≤ x 0) :
    IsVelocityStrainClose u w s ε' x where
  horizontal := h.horizontal.trans (mul_le_mul_of_nonneg_right hε (by positivity))
  vertical := h.vertical.trans (mul_le_mul_of_nonneg_right hε (by positivity))
  deriv_zero_zero := h.deriv_zero_zero.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
  deriv_zero_one := h.deriv_zero_one.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
  deriv_one_zero := h.deriv_one_zero.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
  deriv_one_one := h.deriv_one_one.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))

/-- **First-order closeness away from the origin is second-order closeness to the strain**: at
`x` in the closed quadrant with `|x| ≥ r₀ > 0`, `ε`-closeness and `|s| ≤ ε'` give the
second-order closeness with `(ε + ε')/r₀`. `InnerComparisons.exists_finiteRankVelocity` uses it at
`|x| ≥ r₀`, where no expansion of the velocities is needed. Proof: the triangle inequality and
`1 ≤ |x|/r₀`. -/
theorem IsVelocityClose.isVelocityStrainClose {u w : ℝ^2 → ℝ^2} {ε ε' s r₀ : ℝ} {x : ℝ^2}
    (h : IsVelocityClose u w ε x) (hs : |s| ≤ ε') (hr₀ : 0 < r₀) (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hxr : r₀ ≤ ‖x‖) : IsVelocityStrainClose u w s ((ε + ε') / r₀) x := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h.partialDeriv 0 0)
  have hε' : 0 ≤ ε' := (abs_nonneg _).trans hs
  have hn : 0 < ‖x‖ := hr₀.trans_le hxr
  have hq : 1 ≤ ‖x‖ / r₀ := (one_le_div hr₀).2 hxr
  have hA : 0 ≤ ε + ε' := add_nonneg hε hε'
  have hx0n : x 0 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 0)
  have hx1n : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
  -- `|x| ≥ r₀` turns a bound `(ε + ε') a` into `(ε + ε')/r₀ · a |x|`
  have key : ∀ a : ℝ, 0 ≤ a → (ε + ε') * a ≤ (ε + ε') / r₀ * (a * ‖x‖) := fun a ha ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]
    have : (ε + ε') * a * r₀ ≤ (ε + ε') * a * ‖x‖ :=
      mul_le_mul_of_nonneg_left hxr (mul_nonneg hA ha)
    nlinarith
  have hsx : ∀ a : ℝ, |s * a| ≤ ε' * |a| := fun a ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  -- the two components and the four derivatives: the triangle inequality with `|s| ≤ ε'`
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc |u x 0 - w x 0 - s * x 0| ≤ |u x 0 - w x 0| + |s * x 0| := abs_sub _ _
      _ ≤ ε * x 0 + ε' * x 0 := by
          refine add_le_add h.horizontal ?_
          simpa [abs_of_nonneg hx0] using hsx (x 0)
      _ = (ε + ε') * x 0 := by ring
      _ ≤ _ := key _ hx0
  · calc |u x 1 - w x 1 + s * x 1| ≤ |u x 1 - w x 1| + |s * x 1| := abs_add_le _ _
      _ ≤ ε * x 1 + ε' * x 1 := by
          refine add_le_add h.vertical ?_
          simpa [abs_of_nonneg hx1] using hsx (x 1)
      _ = (ε + ε') * x 1 := by ring
      _ ≤ (ε + ε') * ‖x‖ := mul_le_mul_of_nonneg_left hx1n hA
      _ ≤ (ε + ε') / r₀ * (‖x‖ * ‖x‖) := key _ hn.le
      _ = _ := by ring
  · calc _ ≤ |(∂[0] fun y ↦ u y 0) x - (∂[0] fun y ↦ w y 0) x| + |s| := abs_sub _ _
      _ ≤ ε + ε' := add_le_add (h.partialDeriv 0 0) hs
      _ = (ε + ε') * 1 := by ring
      _ ≤ (ε + ε') / r₀ * (1 * ‖x‖) := key 1 zero_le_one
      _ = _ := by ring
  · calc _ ≤ ε := h.partialDeriv 0 1
      _ ≤ (ε + ε') * 1 := by linarith
      _ ≤ (ε + ε') / r₀ * (1 * ‖x‖) := key 1 zero_le_one
      _ = _ := by ring
  · calc _ ≤ ε := h.partialDeriv 1 0
      _ ≤ (ε + ε') * 1 := by linarith
      _ ≤ (ε + ε') / r₀ * (1 * ‖x‖) := key 1 zero_le_one
      _ = _ := by ring
  · calc _ ≤ |(∂[1] fun y ↦ u y 1) x - (∂[1] fun y ↦ w y 1) x| + |s| := abs_add_le _ _
      _ ≤ ε + ε' := add_le_add (h.partialDeriv 1 1) hs
      _ = (ε + ε') * 1 := by ring
      _ ≤ (ε + ε') / r₀ * (1 * ‖x‖) := key 1 zero_le_one
      _ = _ := by ring

/-- **Second-order closeness is additive** in the two velocity fields, at a point where all four
fields are differentiable: the strains and the constants add. -/
theorem IsVelocityStrainClose.add {u₁ u₂ w₁ w₂ : ℝ^2 → ℝ^2} {s₁ s₂ ε₁ ε₂ : ℝ} {x : ℝ^2}
    (h₁ : IsVelocityStrainClose u₁ w₁ s₁ ε₁ x) (h₂ : IsVelocityStrainClose u₂ w₂ s₂ ε₂ x)
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hw₁ : DifferentiableAt ℝ w₁ x) (hw₂ : DifferentiableAt ℝ w₂ x) :
    IsVelocityStrainClose (fun y ↦ u₁ y + u₂ y) (fun y ↦ w₁ y + w₂ y) (s₁ + s₂) (ε₁ + ε₂) x := by
  have hc : ∀ {v : ℝ^2 → ℝ^2}, DifferentiableAt ℝ v x → ∀ k : Fin 2,
      DifferentiableAt ℝ (fun y ↦ v y k) x := fun hv k ↦
    (EuclideanSpace.proj k : ℝ^2 →L[ℝ] ℝ).differentiableAt.comp x hv
  have hd : ∀ (j k : Fin 2) {v v' : ℝ^2 → ℝ^2}, DifferentiableAt ℝ v x →
      DifferentiableAt ℝ v' x →
      (∂[j] fun y ↦ (v y + v' y) k) x = (∂[j] fun y ↦ v y k) x + (∂[j] fun y ↦ v' y k) x :=
    fun j k v v' hv hv' ↦ by
      simp only [PiLp.add_apply]
      exact partialDeriv_add (hc hv k) (hc hv' k)
  obtain ⟨a0, a1, a00, a01, a10, a11⟩ := h₁
  obtain ⟨b0, b1, b00, b01, b10, b11⟩ := h₂
  -- each of the six quantities is the sum of those of the two pairs of fields
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc |(u₁ x + u₂ x) 0 - (w₁ x + w₂ x) 0 - (s₁ + s₂) * x 0|
        = |(u₁ x 0 - w₁ x 0 - s₁ * x 0) + (u₂ x 0 - w₂ x 0 - s₂ * x 0)| := by
          simp only [PiLp.add_apply]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a0 b0)
      _ = _ := by ring
  · calc |(u₁ x + u₂ x) 1 - (w₁ x + w₂ x) 1 + (s₁ + s₂) * x 1|
        = |(u₁ x 1 - w₁ x 1 + s₁ * x 1) + (u₂ x 1 - w₂ x 1 + s₂ * x 1)| := by
          simp only [PiLp.add_apply]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a1 b1)
      _ = _ := by ring
  · rw [hd 0 0 hu₁ hu₂, hd 0 0 hw₁ hw₂]
    calc _ = |((∂[0] fun y ↦ u₁ y 0) x - (∂[0] fun y ↦ w₁ y 0) x - s₁) +
          ((∂[0] fun y ↦ u₂ y 0) x - (∂[0] fun y ↦ w₂ y 0) x - s₂)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a00 b00)
      _ = _ := by ring
  · rw [hd 0 1 hu₁ hu₂, hd 0 1 hw₁ hw₂]
    calc _ = |((∂[0] fun y ↦ u₁ y 1) x - (∂[0] fun y ↦ w₁ y 1) x) +
          ((∂[0] fun y ↦ u₂ y 1) x - (∂[0] fun y ↦ w₂ y 1) x)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a01 b01)
      _ = _ := by ring
  · rw [hd 1 0 hu₁ hu₂, hd 1 0 hw₁ hw₂]
    calc _ = |((∂[1] fun y ↦ u₁ y 0) x - (∂[1] fun y ↦ w₁ y 0) x) +
          ((∂[1] fun y ↦ u₂ y 0) x - (∂[1] fun y ↦ w₂ y 0) x)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a10 b10)
      _ = _ := by ring
  · rw [hd 1 1 hu₁ hu₂, hd 1 1 hw₁ hw₂]
    calc _ = |((∂[1] fun y ↦ u₁ y 1) x - (∂[1] fun y ↦ w₁ y 1) x + s₁) +
          ((∂[1] fun y ↦ u₂ y 1) x - (∂[1] fun y ↦ w₂ y 1) x + s₂)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a11 b11)
      _ = _ := by ring

/-- `IsVelocityStrainClose u w s ε x` depends on `w` only near `x`. -/
theorem IsVelocityStrainClose.congr_right {u w w' : ℝ^2 → ℝ^2} {s ε : ℝ} {x : ℝ^2}
    (h : IsVelocityStrainClose u w s ε x) (hw : w =ᶠ[𝓝 x] w') :
    IsVelocityStrainClose u w' s ε x := by
  have e : ∀ k : Fin 2, (fun y ↦ w y k) =ᶠ[𝓝 x] fun y ↦ w' y k := fun k ↦
    hw.mono fun y hy ↦ by simp only [hy]
  obtain ⟨a0, a1, a00, a01, a10, a11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw.self_of_nhds]; exact a0
  · rw [← hw.self_of_nhds]; exact a1
  · rw [← partialDeriv_congr_nhds 0 (e 0)]; exact a00
  · rw [← partialDeriv_congr_nhds 0 (e 1)]; exact a01
  · rw [← partialDeriv_congr_nhds 1 (e 0)]; exact a10
  · rw [← partialDeriv_congr_nhds 1 (e 1)]; exact a11

/-- **The second-order closeness of the perturbation from that of its two parts**: at a comparison
point, with `φ = φ₁ + φ₂` (`φ₁` the stream of `ω₁`) and the half-plane stream `ψ = ψ₁ + ψ₂`
(`ψ₂` the mode stream of `ω̂₂`), the 3D velocity of `φ` and the planar velocity of `ψ` are
second-order close to the strain with `ε₁ + ε₂` if the two parts are, each with its own strain.
It reduces the expansion of the velocity of the whole perturbation to the two parts
(`InnerComparisons.exists_finiteRankVelocity_of_parts`, `exists_velocityTermDifference_near`).
Proof: the velocities and the strains are additive (`IsComparisonPoint.velocity`, `.strain`,
`streamStrain_sum_smul`), and `IsVelocityStrainClose.add` applies. -/
theorem SplitHistory.IsComparisonPoint.isVelocityStrainClose {S : SplitHistory} {P : FrozenProfile}
    {D : FiniteRankData} {χ : ℝ → ℝ} {ν : ℝ} {ψ : ℝ^2 → ℝ} {t : ℝ} {x : ℝ^2}
    (h : S.IsComparisonPoint P D χ ν ψ t x)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ)
    (hψ₂ : IsHalfPlaneStream (S.perturbation P χ ν t - S.remainder t).omega (S.modeStream t))
    {ε₁ ε₂ : ℝ}
    (h₁ : IsVelocityStrainClose (rescaledVelocity (S.scale t) (S.remainderStream t))
      (planarStreamVelocity fun y ↦ ψ y - S.modeStream t y)
      (rescaledStrain (S.scale t) (S.remainderStream t) -
        streamStrain fun y ↦ ψ y - S.modeStream t y) ε₁ x)
    (h₂ : IsVelocityStrainClose
      (rescaledVelocity (S.scale t) fun y ↦ S.stream t y - S.remainderStream t y)
      (planarStreamVelocity (S.modeStream t))
      (rescaledStrain (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) -
        streamStrain (S.modeStream t)) ε₂ x) :
    IsVelocityStrainClose (rescaledVelocity (S.scale t) (S.stream t)) (planarStreamVelocity ψ)
      (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ) (ε₁ + ε₂) x := by
  set ψ₂ := S.modeStream t with hψ₂def
  set ψ₁ : ℝ^2 → ℝ := fun y ↦ ψ y - ψ₂ y with hψ₁def
  have hC₁ : ContDiffOn ℝ 2 ψ₁ {y | 0 ≤ y 1} := hψ.contDiffOn.sub hψ₂.contDiffOn
  have hC₂ : ContDiffOn ℝ 2 ψ₂ {y | 0 ≤ y 1} := hψ₂.contDiffOn
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem h.mem
  -- the strains
  have hsum : ψ = ψ₁ + ψ₂ := by funext y; simp [hψ₁def]
  have hss : streamStrain ψ = streamStrain ψ₁ + streamStrain ψ₂ := by
    have e := streamStrain_sum_smul (Finset.univ : Finset (Fin 2)) (fun _ ↦ (1 : ℝ)) ![ψ₁, ψ₂]
      (fun k _ ↦ by fin_cases k <;> simpa)
    simp only [Fin.sum_univ_two, one_smul, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e
    rw [hsum, e]
  -- the planar velocities near `x`
  have hU : ∀ᶠ y in 𝓝 x, y ∈ upperHalfPlane := isOpen_upperHalfPlane.mem_nhds h.mem
  have hw : planarStreamVelocity ψ =ᶠ[𝓝 x]
      fun y ↦ planarStreamVelocity ψ₁ y + planarStreamVelocity ψ₂ y := by
    filter_upwards [hU] with y hy
    have hHy := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
    have d₁ : DifferentiableAt ℝ ψ₁ y :=
      ((hC₁.contDiffAt hHy).differentiableAt (by norm_num))
    have d₂ : DifferentiableAt ℝ ψ₂ y :=
      ((hC₂.contDiffAt hHy).differentiableAt (by norm_num))
    have e : ∀ k : Fin 2, (∂[k] ψ) y = (∂[k] ψ₁) y + (∂[k] ψ₂) y := fun k ↦ by
      rw [hsum]; exact partialDeriv_add d₁ d₂
    have c0 : planarStreamVelocity ψ y 0 =
        planarStreamVelocity ψ₁ y 0 + planarStreamVelocity ψ₂ y 0 := by
      simp only [planarStreamVelocity_apply_zero, e 1]; ring
    have c1 : planarStreamVelocity ψ y 1 =
        planarStreamVelocity ψ₁ y 1 + planarStreamVelocity ψ₂ y 1 := by
      simp only [planarStreamVelocity_apply_one, e 0]
    ext k
    fin_cases k
    · simpa [PiLp.add_apply] using c0
    · simpa [PiLp.add_apply] using c1
  have hdw₁ : DifferentiableAt ℝ (planarStreamVelocity ψ₁) x :=
    (contDiffAt_planarStreamVelocity (n := 1) (hC₁.contDiffAt hH)).differentiableAt
      (by norm_num)
  have hdw₂ : DifferentiableAt ℝ (planarStreamVelocity ψ₂) x :=
    (contDiffAt_planarStreamVelocity (n := 1) (hC₂.contDiffAt hH)).differentiableAt
      (by norm_num)
  -- add the two parts: the 3D velocity and its strain are additive at a comparison point
  have hadd := h₁.add h₂ (h.remainderVelocity.differentiableAt (by norm_num))
    (h.modeVelocity.differentiableAt (by norm_num)) hdw₁ hdw₂
  rw [h.velocity, h.strain, hss]
  have e : rescaledStrain (S.scale t) (S.remainderStream t) +
      rescaledStrain (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) -
        (streamStrain ψ₁ + streamStrain ψ₂) =
      (rescaledStrain (S.scale t) (S.remainderStream t) - streamStrain ψ₁) +
        (rescaledStrain (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) -
          streamStrain ψ₂) := by ring
  rw [e]
  exact hadd.congr_right hw.symm

/-! ### The components of the velocity-term difference -/

section Components

variable {c : ℝ} {φ ψ : ℝ^2 → ℝ} (G : PerturbationState) {x : ℝ^2}

/-- The `k`-th diagonal component of the jet correction at a point. -/
private theorem jetCorrection_component (k : Fin 3) :
    (∑ i, ((rescaledStrain c φ - streamStrain ψ) * G.originJet i) • nonlinearRange i).component
        k x =
      (rescaledStrain c φ - streamStrain ψ) * G.originJet k * (nonlinearRange k).component k x :=
  sum_smul_nonlinearRange_component _ k x

/-- **The vorticity component of the velocity-term difference** on the open upper half-plane:
`-Δu·∇G₁ + s G₁ - s D²₀G(0) f_{χ,1}`, with `Δu = u_E(φ) - ∇^⊥ψ` the difference of the 3D and the
planar velocity and `s = u_x(φ)(0) - c_ω(ψ)` the difference of their strains. In this form the
strain parts cancel near the origin (`abs_velocityTermDifference_component_le`). Proof: the
definitions, with the velocity of `ψ` written with ordinary derivatives on the open upper
half-plane (`streamVelocity_eqOn`). -/
theorem velocityTermDifference_omega_eq (hx : x ∈ upperHalfPlane) :
    (velocityTermDifference c φ ψ G).omega x =
      -((rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0) * (∂[0] G.omega) x +
          (rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1) * (∂[1] G.omega) x) +
        (rescaledStrain c φ - streamStrain ψ) * G.omega x -
        (rescaledStrain c φ - streamStrain ψ) * G.originJet 0 * (nonlinearRange 0).omega x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hjet := jetCorrection_component (c := c) (φ := φ) (ψ := ψ) (x := x) G 0
  obtain ⟨su, sv, -, -, -⟩ := streamVelocity_eqOn ψ hx
  simp only [PerturbationState.component_zero] at hjet
  simp only [velocityTermDifference, PerturbationState.sub_omega, PerturbationState.add_omega,
    Pi.sub_apply, Pi.add_apply, hjet, rescaledStretch, stretchTerm, advectiveDerivative,
    transportTerm, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two,
    partialDerivWithin_of_mem_nhds _ hH, su, sv, planarStreamVelocity_apply_zero,
    planarStreamVelocity_apply_one]
  ring

/-- **The `η` component of the velocity-term difference** on the open upper half-plane:
`-Δu·∇G₂ + (2s - ∂₀Δu₀) G₂ - ∂₀Δu₁ G₃ - s D²₁G(0) f_{χ,2}`, with `Δu` and `s` as in
`velocityTermDifference_omega_eq`. Besides the transport it has the two rate terms with the
gradient of `Δu`, which the near-origin estimate bounds separately. Proof: the definitions, as
for the vorticity component. -/
theorem velocityTermDifference_eta_eq (hx : x ∈ upperHalfPlane) :
    (velocityTermDifference c φ ψ G).eta x =
      -((rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0) * (∂[0] G.eta) x +
          (rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1) * (∂[1] G.eta) x) +
        (2 * (rescaledStrain c φ - streamStrain ψ) -
          ((∂[0] fun y ↦ rescaledVelocity c φ y 0) x -
            (∂[0] fun y ↦ planarStreamVelocity ψ y 0) x)) * G.eta x -
        ((∂[0] fun y ↦ rescaledVelocity c φ y 1) x -
          (∂[0] fun y ↦ planarStreamVelocity ψ y 1) x) * G.xi x -
        (rescaledStrain c φ - streamStrain ψ) * G.originJet 1 * (nonlinearRange 1).eta x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hjet := jetCorrection_component (c := c) (φ := φ) (ψ := ψ) (x := x) G 1
  obtain ⟨su, sv, sux, -, svx⟩ := streamVelocity_eqOn ψ hx
  simp only [PerturbationState.component_one] at hjet
  have e0 : (fun y ↦ planarStreamVelocity ψ y 0) = fun y ↦ -(∂[1] ψ) y := by
    funext y; simp
  have e1 : (fun y ↦ planarStreamVelocity ψ y 1) = fun y ↦ (∂[0] ψ) y := by
    funext y; simp
  rw [e0, e1, partialDeriv_neg_fun]
  simp only [velocityTermDifference, PerturbationState.sub_eta, PerturbationState.add_eta,
    Pi.sub_apply, Pi.add_apply, hjet, rescaledStretch, stretchTerm, advectiveDerivative,
    transportTerm, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two,
    partialDerivWithin_of_mem_nhds _ hH, su, sv, sux, svx, planarStreamVelocity_apply_zero,
    planarStreamVelocity_apply_one]
  ring

/-- **The `ξ` component of the velocity-term difference** on the open upper half-plane, for a
stream `ψ` that is `C²` at the point: `-Δu·∇G₃ + (2s - ∂₁Δu₁) G₃ - ∂₁Δu₀ G₂ - s D²₂G(0) f_{χ,3}`,
with `Δu` and `s` as in `velocityTermDifference_omega_eq`. The 3D velocity is not divergence
free, so `∂₁Δu₁` stays in the formula. Proof: the definitions; the planar `∂₁u₁ = ψ_xy` is `-u_x`
by the symmetry of the second derivatives of `ψ`. -/
theorem velocityTermDifference_xi_eq (hx : x ∈ upperHalfPlane) (hψ : ContDiffAt ℝ 2 ψ x) :
    (velocityTermDifference c φ ψ G).xi x =
      -((rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0) * (∂[0] G.xi) x +
          (rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1) * (∂[1] G.xi) x) +
        (2 * (rescaledStrain c φ - streamStrain ψ) -
          ((∂[1] fun y ↦ rescaledVelocity c φ y 1) x -
            (∂[1] fun y ↦ planarStreamVelocity ψ y 1) x)) * G.xi x -
        ((∂[1] fun y ↦ rescaledVelocity c φ y 0) x -
          (∂[1] fun y ↦ planarStreamVelocity ψ y 0) x) * G.eta x -
        (rescaledStrain c φ - streamStrain ψ) * G.originJet 2 * (nonlinearRange 2).xi x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hjet := jetCorrection_component (c := c) (φ := φ) (ψ := ψ) (x := x) G 2
  obtain ⟨su, sv, sux, suy, -⟩ := streamVelocity_eqOn ψ hx
  simp only [PerturbationState.component_two] at hjet
  have e0 : (fun y ↦ planarStreamVelocity ψ y 0) = fun y ↦ -(∂[1] ψ) y := by
    funext y; simp
  have e1 : (fun y ↦ planarStreamVelocity ψ y 1) = fun y ↦ (∂[0] ψ) y := by
    funext y; simp
  have hcomm := partialDeriv_partialDeriv_comm_at 1 0 hψ
  rw [e0, e1, partialDeriv_neg_fun, hcomm]
  simp only [velocityTermDifference, PerturbationState.sub_xi, PerturbationState.add_xi,
    Pi.sub_apply, Pi.add_apply, hjet, rescaledStretch, stretchTerm, advectiveDerivative,
    transportTerm, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two,
    partialDerivWithin_of_mem_nhds _ hH, su, sv, sux, suy, planarStreamVelocity_apply_zero,
    planarStreamVelocity_apply_one]
  ring

end Components

/-! ### The cancellation of the quadratic jets -/

section Algebra

variable {s a g0 g1 h h0 h1 n Δ0 Δ1 x0 x1 r S K E : ℝ}

/-- `|p q| ≤ P Q` from `|p| ≤ P` and `|q| ≤ Q`. -/
private theorem abs_mul_le_mul' {p q P Q : ℝ} (hp : |p| ≤ P) (hq : |q| ≤ Q) : |p * q| ≤ P * Q := by
  rw [abs_mul]
  exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)

/-- The strain part of the vorticity and `η` components after the jet cancellation:
`|s (a (x₀ x₁ - n) + h - x₀ h₀ + x₁ h₁)| ≤ S (K² + 3K) x₀ r²`. -/
private theorem abs_strainPart_le (hs : |s| ≤ S) (ha : |a| ≤ K)
    (hn : |x0 * x1 - n| ≤ K * (x0 * r ^ 2))
    (hh : |h| ≤ K * (x0 * r ^ 2)) (hh0 : |h0| ≤ K * r ^ 2) (hh1 : |h1| ≤ K * (x0 * r))
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx1r : x1 ≤ r) :
    |s * (a * (x0 * x1 - n) + h - x0 * h0 + x1 * h1)| ≤ S * (K * K + 3 * K) * (x0 * r ^ 2) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans ha
  have hr : 0 ≤ r := hx1.trans hx1r
  have h1' : |x1 * h1| ≤ K * (x0 * r ^ 2) := by
    rw [abs_mul, abs_of_nonneg hx1]
    calc x1 * |h1| ≤ r * (K * (x0 * r)) := mul_le_mul hx1r hh1 (abs_nonneg _) hr
      _ = K * (x0 * r ^ 2) := by ring
  have h0' : |x0 * h0| ≤ K * (x0 * r ^ 2) := by
    rw [abs_mul, abs_of_nonneg hx0]
    calc x0 * |h0| ≤ x0 * (K * r ^ 2) := mul_le_mul_of_nonneg_left hh0 hx0
      _ = K * (x0 * r ^ 2) := by ring
  have hin : |a * (x0 * x1 - n) + h - x0 * h0 + x1 * h1| ≤ (K * K + 3 * K) * (x0 * r ^ 2) := by
    calc |a * (x0 * x1 - n) + h - x0 * h0 + x1 * h1|
        ≤ |a * (x0 * x1 - n)| + |h| + |x0 * h0| + |x1 * h1| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
            (add_le_add ((abs_add_le _ _)) le_rfl)) le_rfl)
      _ ≤ K * (K * (x0 * r ^ 2)) + K * (x0 * r ^ 2) + K * (x0 * r ^ 2) + K * (x0 * r ^ 2) := by
          gcongr
          exact abs_mul_le_mul' ha hn
      _ = (K * K + 3 * K) * (x0 * r ^ 2) := by ring
  calc |s * (a * (x0 * x1 - n) + h - x0 * h0 + x1 * h1)|
      ≤ S * ((K * K + 3 * K) * (x0 * r ^ 2)) := abs_mul_le_mul' hs hin
    _ = S * (K * K + 3 * K) * (x0 * r ^ 2) := by ring

/-- The transport by the remainder `V = Δu - s (x₀, -x₁)`:
`|(Δ₀ - s x₀) g₀ + (Δ₁ + s x₁) g₁| ≤ 2 E K x₀ r²` from `|g₀| ≤ K r`, `|g₁| ≤ K x₀`. -/
private theorem abs_transportPart_le (hd0 : |Δ0 - s * x0| ≤ E * (x0 * r))
    (hd1 : |Δ1 + s * x1| ≤ E * r ^ 2) (hg0 : |g0| ≤ K * r) (hg1 : |g1| ≤ K * x0) :
    |(Δ0 - s * x0) * g0 + (Δ1 + s * x1) * g1| ≤ 2 * E * K * (x0 * r ^ 2) := by
  calc |(Δ0 - s * x0) * g0 + (Δ1 + s * x1) * g1|
      ≤ |(Δ0 - s * x0) * g0| + |(Δ1 + s * x1) * g1| := abs_add_le _ _
    _ ≤ E * (x0 * r) * (K * r) + E * r ^ 2 * (K * x0) :=
        add_le_add (abs_mul_le_mul' hd0 hg0) (abs_mul_le_mul' hd1 hg1)
    _ = 2 * E * K * (x0 * r ^ 2) := by ring

/-- A product of a rate error `O(E r)` and a component `O(K x₀ r)` is `O(E K x₀ r²)`. -/
private theorem abs_ratePart_le {p q : ℝ} (hp : |p| ≤ E * r) (hq : |q| ≤ K * (x0 * r)) :
    |p * q| ≤ E * K * (x0 * r ^ 2) := by
  calc |p * q| ≤ E * r * (K * (x0 * r)) := abs_mul_le_mul' hp hq
    _ = E * K * (x0 * r ^ 2) := by ring

/-- **The vorticity component near the origin**: with `G₁ = a x₀ x₁ + h`,
`∂₀G₁ = a x₁ + h₀`, `∂₁G₁ = a x₀ + h₁`, the strain parts of `-Δu·∇G₁ + s G₁ - s a n` cancel to
`s (a (x₀ x₁ - n) + h - x₀ h₀ + x₁ h₁)`. -/
private theorem abs_omega_le (hs : |s| ≤ S) (ha : |a| ≤ K) (hn : |x0 * x1 - n| ≤ K * (x0 * r ^ 2))
    (hh : |h| ≤ K * (x0 * r ^ 2)) (hh0 : |h0| ≤ K * r ^ 2) (hh1 : |h1| ≤ K * (x0 * r))
    (hd0 : |Δ0 - s * x0| ≤ E * (x0 * r)) (hd1 : |Δ1 + s * x1| ≤ E * r ^ 2)
    (hg0 : |a * x1 + h0| ≤ K * r) (hg1 : |a * x0 + h1| ≤ K * x0) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1)
    (hx1r : x1 ≤ r) :
    |-(Δ0 * (a * x1 + h0) + Δ1 * (a * x0 + h1)) + s * (a * (x0 * x1) + h) - s * a * n| ≤
      (S * (K * K + 3 * K) + 2 * E * K) * (x0 * r ^ 2) := by
  have e : -(Δ0 * (a * x1 + h0) + Δ1 * (a * x0 + h1)) + s * (a * (x0 * x1) + h) - s * a * n =
      s * (a * (x0 * x1 - n) + h - x0 * h0 + x1 * h1) -
        ((Δ0 - s * x0) * (a * x1 + h0) + (Δ1 + s * x1) * (a * x0 + h1)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have := abs_strainPart_le hs ha hn hh hh0 hh1 hx0 hx1 hx1r
  have := abs_transportPart_le hd0 hd1 hg0 hg1
  linarith

/-- **The `η` component near the origin**: the vorticity cancellation plus the rate terms
`(s - ∂₀Δu₀) G₂` and `∂₀Δu₁ G₃`, each `O(E K x₀ r²)`. -/
private theorem abs_eta_le {D0 D1 gξ : ℝ} (hs : |s| ≤ S) (ha : |a| ≤ K)
    (hn : |x0 * x1 - n| ≤ K * (x0 * r ^ 2))
    (hh : |h| ≤ K * (x0 * r ^ 2)) (hh0 : |h0| ≤ K * r ^ 2) (hh1 : |h1| ≤ K * (x0 * r))
    (hd0 : |Δ0 - s * x0| ≤ E * (x0 * r)) (hd1 : |Δ1 + s * x1| ≤ E * r ^ 2)
    (hD0 : |D0 - s| ≤ E * r) (hD1 : |D1| ≤ E * r)
    (hg0 : |a * x1 + h0| ≤ K * r) (hg1 : |a * x0 + h1| ≤ K * x0)
    (hg : |a * (x0 * x1) + h| ≤ K * (x0 * r)) (hgξ : |gξ| ≤ K * (x0 * r)) (hx0 : 0 ≤ x0)
    (hx1 : 0 ≤ x1) (hx1r : x1 ≤ r) :
    |-(Δ0 * (a * x1 + h0) + Δ1 * (a * x0 + h1)) + (2 * s - D0) * (a * (x0 * x1) + h) -
        D1 * gξ - s * a * n| ≤
      (S * (K * K + 3 * K) + 4 * E * K) * (x0 * r ^ 2) := by
  have e : -(Δ0 * (a * x1 + h0) + Δ1 * (a * x0 + h1)) + (2 * s - D0) * (a * (x0 * x1) + h) -
        D1 * gξ - s * a * n =
      s * (a * (x0 * x1 - n) + h - x0 * h0 + x1 * h1) -
        ((Δ0 - s * x0) * (a * x1 + h0) + (Δ1 + s * x1) * (a * x0 + h1)) -
        ((D0 - s) * (a * (x0 * x1) + h) + D1 * gξ) := by ring
  rw [e]
  have k1 := abs_strainPart_le hs ha hn hh hh0 hh1 hx0 hx1 hx1r
  have k2 := abs_transportPart_le hd0 hd1 hg0 hg1
  have k3 := abs_ratePart_le hD0 hg
  have k4 := abs_ratePart_le hD1 hgξ
  have k5 := abs_add_le ((D0 - s) * (a * (x0 * x1) + h)) (D1 * gξ)
  have k6 := abs_sub (s * (a * (x0 * x1 - n) + h - x0 * h0 + x1 * h1))
    ((Δ0 - s * x0) * (a * x1 + h0) + (Δ1 + s * x1) * (a * x0 + h1))
  have k7 := abs_sub (s * (a * (x0 * x1 - n) + h - x0 * h0 + x1 * h1) -
    ((Δ0 - s * x0) * (a * x1 + h0) + (Δ1 + s * x1) * (a * x0 + h1)))
    ((D0 - s) * (a * (x0 * x1) + h) + D1 * gξ)
  linarith

/-- **The `ξ` component near the origin**: with `G₃ = a x₀²/2 + h`, `∂₀G₃ = a x₀ + h₀`,
`∂₁G₃ = h₁`, the strain parts of `-Δu·∇G₃ + (2s - ∂₁Δu₁) G₃ - s a n` cancel to
`s (a (x₀²/2 - n) + 3h - x₀ h₀ + x₁ h₁)`, and the rate terms `(∂₁Δu₁ + s) G₃`, `∂₁Δu₀ G₂` are
`O(E K x₀ r²)`. -/
private theorem abs_xi_le {D0 D1 gη : ℝ} (hs : |s| ≤ S) (ha : |a| ≤ K)
    (hn : |x0 ^ 2 / 2 - n| ≤ K * (x0 * r ^ 2))
    (hh : |h| ≤ K * (x0 * r ^ 2)) (hh0 : |h0| ≤ K * r ^ 2) (hh1 : |h1| ≤ K * (x0 * r))
    (hd0 : |Δ0 - s * x0| ≤ E * (x0 * r)) (hd1 : |Δ1 + s * x1| ≤ E * r ^ 2)
    (hD1 : |D1 + s| ≤ E * r) (hD0 : |D0| ≤ E * r)
    (hg0 : |a * x0 + h0| ≤ K * r) (hg1 : |h1| ≤ K * x0)
    (hg : |a * (x0 ^ 2 / 2) + h| ≤ K * (x0 * r)) (hgη : |gη| ≤ K * (x0 * r)) (hx0 : 0 ≤ x0)
    (hx1 : 0 ≤ x1) (hx1r : x1 ≤ r) :
    |-(Δ0 * (a * x0 + h0) + Δ1 * h1) + (2 * s - D1) * (a * (x0 ^ 2 / 2) + h) - D0 * gη -
        s * a * n| ≤
      (S * (K * K + 5 * K) + 4 * E * K) * (x0 * r ^ 2) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans ha
  have hr : 0 ≤ r := hx1.trans hx1r
  -- the strain part, the transport by `Δu - s (x₀, -x₁)` and the two rate terms
  have e : -(Δ0 * (a * x0 + h0) + Δ1 * h1) + (2 * s - D1) * (a * (x0 ^ 2 / 2) + h) - D0 * gη -
        s * a * n =
      s * (a * (x0 ^ 2 / 2 - n) + 3 * h - x0 * h0 + x1 * h1) -
        ((Δ0 - s * x0) * (a * x0 + h0) + (Δ1 + s * x1) * h1) -
        ((D1 + s) * (a * (x0 ^ 2 / 2) + h) + D0 * gη) := by ring
  rw [e]
  have k1' : |x1 * h1| ≤ K * (x0 * r ^ 2) := by
    rw [abs_mul, abs_of_nonneg hx1]
    calc x1 * |h1| ≤ r * (K * (x0 * r)) := mul_le_mul hx1r hh1 (abs_nonneg _) hr
      _ = K * (x0 * r ^ 2) := by ring
  have k0' : |x0 * h0| ≤ K * (x0 * r ^ 2) := by
    rw [abs_mul, abs_of_nonneg hx0]
    calc x0 * |h0| ≤ x0 * (K * r ^ 2) := mul_le_mul_of_nonneg_left hh0 hx0
      _ = K * (x0 * r ^ 2) := by ring
  -- the strain part after the cancellation of the jet is of third order
  have hin : |a * (x0 ^ 2 / 2 - n) + 3 * h - x0 * h0 + x1 * h1| ≤
      (K * K + 5 * K) * (x0 * r ^ 2) := by
    have e3 : |3 * h| = 3 * |h| := by rw [abs_mul]; norm_num
    calc |a * (x0 ^ 2 / 2 - n) + 3 * h - x0 * h0 + x1 * h1|
        ≤ |a * (x0 ^ 2 / 2 - n)| + |3 * h| + |x0 * h0| + |x1 * h1| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
            (add_le_add ((abs_add_le _ _)) le_rfl)) le_rfl)
      _ ≤ K * (K * (x0 * r ^ 2)) + 3 * (K * (x0 * r ^ 2)) + K * (x0 * r ^ 2) +
          K * (x0 * r ^ 2) := by
          rw [e3]
          gcongr
          exact abs_mul_le_mul' ha hn
      _ = (K * K + 5 * K) * (x0 * r ^ 2) := by ring
  have k1 : |s * (a * (x0 ^ 2 / 2 - n) + 3 * h - x0 * h0 + x1 * h1)| ≤
      S * ((K * K + 5 * K) * (x0 * r ^ 2)) := abs_mul_le_mul' hs hin
  have k2 := abs_transportPart_le (g1 := h1) hd0 hd1 hg0 hg1
  have k3 := abs_ratePart_le hD1 hg
  have k4 := abs_ratePart_le hD0 hgη
  have k5 := abs_add_le ((D1 + s) * (a * (x0 ^ 2 / 2) + h)) (D0 * gη)
  have k6 := abs_sub (s * (a * (x0 ^ 2 / 2 - n) + 3 * h - x0 * h0 + x1 * h1))
    ((Δ0 - s * x0) * (a * x0 + h0) + (Δ1 + s * x1) * h1)
  have k7 := abs_sub (s * (a * (x0 ^ 2 / 2 - n) + 3 * h - x0 * h0 + x1 * h1) -
    ((Δ0 - s * x0) * (a * x0 + h0) + (Δ1 + s * x1) * h1))
    ((D1 + s) * (a * (x0 ^ 2 / 2) + h) + D0 * gη)
  nlinarith

end Algebra

/-! ### The field -/

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν₂ K ν₁ γ : ℝ}

/-- **The velocity-term difference on `Ŵ₂` near the origin**: at a point of the quadrant where
the velocities are second-order close to the strain with `E` (`IsVelocityStrainClose`), with
`|s| ≤ S` and the near-origin bounds of the state and of the nonlinear ranges with `K₁` (those of
`Ŵ₂` inside `finiteRankRadius B`), every component is at most
`(S (K₁² + 5 K₁) + 4 E K₁) x₀ |x|²`. The bounds of the state are `|D²ⱼG(0)| ≤ K₁`,
`|Gⱼ| ≤ K₁ x₀ |x|`, `|∂₀Gⱼ| ≤ K₁ |x|`, `|∂₁Gⱼ| ≤ K₁ x₀` and, for the jet remainders,
`|hⱼ| ≤ K₁ x₀ |x|²`, `|∂₀hⱼ| ≤ K₁ |x|²`, `|∂₁hⱼ| ≤ K₁ x₀ |x|`; the nonlinear ranges have
`|f_{χ,j} - qⱼ| ≤ K₁ x₀ |x|²`. This is the third-order vanishing with the factor `x₀` that the
weights of the energy need near the origin; it is used for the one-point field
(`InnerComparisons.exists_finiteRankVelocity`) and for the Hölder form
(`exists_velocityTermDifference_near`). Proof: with `Gⱼ = D²ⱼG(0) qⱼ + hⱼ` in the formulas of the
components, the strain parts cancel to `s` times `D²ⱼG(0) (qⱼ - f_{χ,j})` and terms of the jet
remainder, and every other term carries `Δu - s (x₀, -x₁)` or an entry of
`∇Δu - s diag(1, -1)`. -/
theorem abs_velocityTermDifference_component_le {c S E K₁ : ℝ} {φ ψ : ℝ^2 → ℝ}
    {G : PerturbationState} {x : ℝ^2} (hx : x ∈ quadrant) (hψ : ContDiffAt ℝ 2 ψ x)
    (hV : IsVelocityStrainClose (rescaledVelocity c φ) (planarStreamVelocity ψ)
      (rescaledStrain c φ - streamStrain ψ) E x)
    (hs : |rescaledStrain c φ - streamStrain ψ| ≤ S) (hE : 0 ≤ E)
    (hd : ∀ j, DifferentiableAt ℝ (G.component j) x)
    (hG : ∀ j, |G.originJet j| ≤ K₁ ∧
      (|G.component j x| ≤ K₁ * (x 0 * ‖x‖) ∧ |(∂[0] (G.component j)) x| ≤ K₁ * ‖x‖ ∧
        |(∂[1] (G.component j)) x| ≤ K₁ * x 0) ∧
      (|G.jetRemainder j x| ≤ K₁ * (x 0 * ‖x‖ ^ 2) ∧
        |(∂[0] (G.jetRemainder j)) x| ≤ K₁ * ‖x‖ ^ 2 ∧
        |(∂[1] (G.jetRemainder j)) x| ≤ K₁ * (x 0 * ‖x‖)))
    (hN : ∀ j, |(nonlinearRange j).component j x - jetMonomial j x| ≤ K₁ * (x 0 * ‖x‖ ^ 2))
    (j : Fin 3) :
    |(velocityTermDifference c φ ψ G).component j x| ≤
      (S * (K₁ * K₁ + 5 * K₁) + 4 * E * K₁) * (x 0 * ‖x‖ ^ 2) := by
  have hxU : x ∈ upperHalfPlane := hx.2
  have hx0 : 0 ≤ x 0 := hx.1.le
  have hx1 : 0 ≤ x 1 := hx.2.le
  have hx1r : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
  have hK₁ : 0 ≤ K₁ := (abs_nonneg _).trans (hG 0).1
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have hp : 0 ≤ x 0 * ‖x‖ ^ 2 := by positivity
  -- the components as jet plus remainder
  have hsplit : ∀ i, G.component i x = G.originJet i * jetMonomial i x + G.jetRemainder i x :=
    fun i ↦ by simp only [PerturbationState.jetRemainder]; ring
  have hder : ∀ i (k : Fin 2), (∂[k] (G.component i)) x =
      G.originJet i * jetMonomialDeriv i k x + (∂[k] (G.jetRemainder i)) x := fun i k ↦ by
    rw [PerturbationState.partialDeriv_jetRemainder G i k (hd i)]; ring
  have hn : ∀ i, |jetMonomial i x - (nonlinearRange i).component i x| ≤
      K₁ * (x 0 * ‖x‖ ^ 2) := fun i ↦ by rw [abs_sub_comm]; exact hN i
  obtain ⟨hV0, hV1, hV00, hV01, hV10, hV11⟩ := hV
  -- the constants of the vorticity and of the `η` component are below that of the statement
  have mono3 : (S * (K₁ * K₁ + 3 * K₁) + 2 * E * K₁) * (x 0 * ‖x‖ ^ 2) ≤
      (S * (K₁ * K₁ + 5 * K₁) + 4 * E * K₁) * (x 0 * ‖x‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ hp
    nlinarith [mul_nonneg hS hK₁, mul_nonneg hE hK₁]
  have mono4 : (S * (K₁ * K₁ + 3 * K₁) + 4 * E * K₁) * (x 0 * ‖x‖ ^ 2) ≤
      (S * (K₁ * K₁ + 5 * K₁) + 4 * E * K₁) * (x 0 * ‖x‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ hp
    nlinarith [mul_nonneg hS hK₁]
  have hq0 : jetMonomial 0 x = x 0 * x 1 := by simp [jetMonomial]
  have hq1 : jetMonomial 1 x = x 0 * x 1 := by simp [jetMonomial]
  have hq2 : jetMonomial 2 x = x 0 ^ 2 / 2 := by simp [jetMonomial]
  obtain ⟨ha0, ⟨hG0, hG00, hG01⟩, hh0, hh00, hh01⟩ := hG 0
  obtain ⟨ha1, ⟨hG1, hG10, hG11⟩, hh1, hh10, hh11⟩ := hG 1
  obtain ⟨ha2, ⟨hG2, hG20, hG21⟩, hh2, hh20, hh21⟩ := hG 2
  have e00 := hder 0 0
  have e01 := hder 0 1
  have e10 := hder 1 0
  have e11 := hder 1 1
  have e20 := hder 2 0
  have e21 := hder 2 1
  simp only [jetMonomialDeriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add] at e00 e01 e10 e11 e20 e21
  have s0 := hsplit 0
  have s1 := hsplit 1
  have s2 := hsplit 2
  rw [hq0] at s0
  rw [hq1] at s1
  rw [hq2] at s2
  have n0 := hn 0
  have n1 := hn 1
  have n2 := hn 2
  rw [hq0] at n0
  rw [hq1] at n1
  rw [hq2] at n2
  simp only [PerturbationState.component_zero, PerturbationState.component_one,
    PerturbationState.component_two] at e00 e01 e10 e11 e20 e21 s0 s1 s2 n0 n1 n2
  simp only [PerturbationState.component_zero, PerturbationState.component_one,
    PerturbationState.component_two] at hG0 hG00 hG01 hG1 hG10 hG11 hG2 hG20 hG21
  rw [e00] at hG00
  rw [e01] at hG01
  rw [e10] at hG10
  rw [e11] at hG11
  rw [e20] at hG20
  rw [e21] at hG21
  -- each component: its formula with the jets inserted, then the cancellation of the strain parts
  fin_cases j
  · change |(velocityTermDifference c φ ψ G).omega x| ≤ _
    rw [velocityTermDifference_omega_eq G hxU, e00, e01, s0]
    exact (abs_omega_le hs ha0 n0 hh0 hh00 hh01 hV0 hV1 hG00 hG01 hx0 hx1 hx1r).trans mono3
  · change |(velocityTermDifference c φ ψ G).eta x| ≤ _
    rw [velocityTermDifference_eta_eq G hxU, e10, e11, s1]
    rw [s1] at hG1
    exact (abs_eta_le hs ha1 n1 hh1 hh10 hh11 hV0 hV1 hV00 hV01 hG10 hG11 hG1 hG2 hx0 hx1
      hx1r).trans (le_of_eq rfl) |>.trans mono4
  · change |(velocityTermDifference c φ ψ G).xi x| ≤ _
    rw [velocityTermDifference_xi_eq G hxU hψ, e20, e21, s2]
    rw [s2] at hG2
    exact abs_xi_le hs ha2 n2 hh2 hh20 hh21 hV0 hV1 hV11 hV10 hG20 hG21 hG2 hG1 hx0 hx1 hx1r

/-- **The field `finiteRankVelocity` of `OnePointComparisons`** (Part I, Section 6.4.9), from
`InnerComparisons` and the second-order closeness of the velocities near the origin: if, for
`ν ≥ ν₀`, `δ ≤ ν₀⁻¹` and every time of the bootstrap premise, the 3D velocity of the
perturbation and the planar velocity of every half-plane stream `ψ` of its vorticity are
second-order close to the strain `s = c_ω,E - c_ω,2D` with `ε = K₀ σ` on the quadrant inside the
radius `r₀ > 0`, then there are `K'` and `ν₁'` such that for `ν ≥ ν₁'` and `δ ≤ ν₁'⁻¹` the
jet-corrected velocity-term difference on `Ŵ₂` is at most `K' σ` in the decaying and the growing
weights on the inner domains. It is the general form of
`InnerComparisons.exists_finiteRankVelocity_of_parts`, which the inner estimate applies. Proof:
away from the origin
`InnerComparisons.perturbationVelocity` and `InnerComparisons.strain` give the second-order
closeness with `2 K σ / r₀`; beyond `finiteRankRadius B` the difference vanishes; inside, the
jets of `Ŵ₂` cancel (`abs_velocityTermDifference_component_le`) and the weights absorb
`x₀ |x|²` (`mul_abs_le_of_abs_le`). The second-order closeness near the origin is the
quantitative near-origin expansion of the 3D velocity of the whole perturbation. It is a
hypothesis of this theorem; `FiniteRankVelocityStrain.lean` proves it for the two parts of the
perturbation. -/
theorem InnerComparisons.exists_finiteRankVelocity (IC : InnerComparisons P D B χ ν₂ K ν₁ γ)
    (hP : P.Spec) (C : Certificates P D B) (hK : 0 ≤ K) (hν₁ : 0 < ν₁) {K₀ ν₀ r₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (hν₀ : 0 < ν₀) (hr₀ : 0 < r₀)
    (hexp : ∀ ν, ν₀ ≤ ν → ∀ δ, δ ≤ ν₀⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ x ∈ quadrant, ‖x‖ < r₀ →
          IsVelocityStrainClose (rescaledVelocity (S.scale t) (S.stream t))
            (planarStreamVelocity ψ) (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ)
            (K₀ * (δ + ν ^ (-γ))) x) :
    ∃ K' ν₁', 0 ≤ K' ∧ 1 ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ i, ∀ x ∈ innerDomain ν (.decay i), ‖x‖ ≤ 2 * S.support t →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component i x| * decayWeight i x ≤
            K' * (δ + ν ^ (-γ)) ∧
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component i x| * growWeight i x ≤
            K' * (δ + ν ^ (-γ)) := by
  set R₀ := finiteRankRadius B with hR₀def
  have hR₀ : 0 ≤ R₀ := (by norm_num : (0 : ℝ) ≤ 20).trans (le_max_right _ _)
  obtain ⟨KG, νG, hKG, hνG, hG⟩ := SplitHistory.exists_finiteRankPart_jet_le (χ := χ) (ν₂ := ν₂)
    hP C R₀
  obtain ⟨KN, hKN, hN⟩ := exists_abs_nonlinearRange_sub_jetMonomial_le (R₀ + 1)
  have hBd := fun i ↦ exists_decayWeight_le i hR₀
  have hBg := fun i ↦ exists_growWeight_le i hR₀
  choose Bd hBd0 hBd using hBd
  choose Bg hBg0 hBg using hBg
  set K₁ := max KG KN with hK₁def
  have hK₁ : 0 ≤ K₁ := hKG.trans (le_max_left _ _)
  set KE := K₀ + 2 * K / r₀ with hKEdef
  have hKE : 0 ≤ KE := by positivity
  set Bw := ∑ i, (Bd i + Bg i) with hBwdef
  have hBw : ∀ i, Bd i ≤ Bw ∧ Bg i ≤ Bw := fun i ↦ by
    have h := Finset.single_le_sum (f := fun i ↦ Bd i + Bg i)
      (fun i _ ↦ add_nonneg (hBd0 i) (hBg0 i)) (Finset.mem_univ i)
    exact ⟨by linarith [hBg0 i], by linarith [hBd0 i]⟩
  have hBw0 : 0 ≤ Bw := (hBd0 0).trans (hBw 0).1
  set M := K * (K₁ * K₁ + 5 * K₁) + 4 * KE * K₁ with hMdef
  have hM : 0 ≤ M := by positivity
  set K' := Bw * (1 + R₀ ^ (1 / 2 : ℝ)) * M with hK'def
  have hK' : 0 ≤ K' := by positivity
  set ν₁' := max (max ν₁ ν₀) (max νG (256 * (R₀ + 1))) with hν₁'def
  have hν₁'G : νG ≤ ν₁' := (le_max_left _ _).trans (le_max_right _ _)
  have hν₁'1 : 1 ≤ ν₁' := hνG.trans hν₁'G
  refine ⟨K', ν₁', hK', hν₁'1, fun ν hν δ hδ S t ht ψ hψ i x hx _ ↦ ?_⟩
  have hν1 : 1 ≤ ν := hν₁'1.trans hν
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  have hν₁'0 : 0 < ν₁' := zero_lt_one.trans_le hν₁'1
  have hδ' : ∀ {μ : ℝ}, 0 < μ → μ ≤ ν₁' → μ ≤ ν ∧ δ ≤ μ⁻¹ := fun hμ hμν ↦
    ⟨hμν.trans hν, hδ.trans (inv_anti₀ hμ hμν)⟩
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  set σ := δ + ν ^ (-γ) with hσdef
  have hσ : 0 ≤ σ := add_nonneg hδ0.le (Real.rpow_nonneg hν0.le _)
  have hxq : x ∈ quadrant := hx.1
  -- the bound for a weight `ρ ≥ 0` with `ρ ≤ B_w (|x₀|^{-1/2} + 1) |x|^{-5/2}` inside `R₀`
  have hT0 : ∀ ρ : ℝ^2 → ℝ, (∀ y, 0 ≤ ρ y) →
      (∀ y : ℝ^2, y ≠ 0 → ‖y‖ ≤ R₀ →
        |ρ y| ≤ Bw * (|y 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖y‖ ^ (-(5 / 2 : ℝ))) →
      |(velocityTermDifference (S.scale t) (S.stream t) ψ
          (S.finiteRankPart P D χ ν t)).component i x| * ρ x ≤ K' * σ := by
    intro ρ hρ0 hρ
    -- beyond `R₀ = finiteRankRadius B` the difference vanishes
    by_cases hxR : R₀ < ‖x‖
    · rw [SplitHistory.finiteRankPart, velocityTermDifference_duhamelSum_component_eq_zero C
        ht.mem.1 (S.scale t) (S.stream t) ψ i hxq.2 hxR, abs_zero, zero_mul]
      positivity
    push Not at hxR
    -- the scale is small
    have hIS := hS.isSupportedRescaledStream_perturbation hP hν0 ht.mem
    have hc : 0 < S.scale t := hIS.scale_pos
    have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
    have hsmall := hS.support t ht.mem
    have hcδ : S.scale t < δ := by
      have h1 : S.scale t * (1 + S.support t) < δ := hsmall.trans_le (min_le_left _ _)
      have h2 : S.scale t ≤ S.scale t * (1 + S.support t) :=
        le_mul_of_one_le_right hc.le (by linarith)
      linarith
    have hδν : δ ≤ (256 * (R₀ + 1))⁻¹ :=
      (hδ' (by positivity) ((le_max_right _ _).trans (le_max_right _ _))).2
    have hcR : 256 * (S.scale t * (R₀ + 1)) < 1 := by
      have h := hcδ.trans_le hδν
      have hpos : 0 < 256 * (R₀ + 1) := by positivity
      have h2 : S.scale t * (256 * (R₀ + 1)) < (256 * (R₀ + 1))⁻¹ * (256 * (R₀ + 1)) :=
        mul_lt_mul_of_pos_right h hpos
      rw [inv_mul_cancel₀ hpos.ne'] at h2
      linarith
    have hxcut : ‖x‖ < cutoffRadius (S.scale t) 4 := by
      rw [cutoffRadius, ← one_div, lt_div_iff₀ (by positivity)]
      norm_num
      nlinarith [norm_nonneg x]
    have hcx : S.scale t * x 1 < 1 := by
      have : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
      nlinarith
    -- the comparison point and the strain
    have hEt : S.energy P χ ν t ≠ ⊤ :=
      ((le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
        ⟨ht.mem.1, le_rfl⟩).trans_lt (ht.energy_lt.trans ENNReal.ofReal_lt_top)).ne
    have hcp := hS.isComparisonPoint hP C hν0 ht.mem hEt hψ hxq.2 hcx.ne
    obtain ⟨hν₁ν, hδ₁⟩ := hδ' hν₁ ((le_max_left _ _).trans (le_max_left _ _))
    obtain ⟨hν₀ν, hδ₀⟩ := hδ' hν₀ ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨hνGν, hδG⟩ := hδ' (zero_lt_one.trans_le hνG) hν₁'G
    have hs : |rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ| ≤ K * σ := by
      rw [hcp.perturbationStrain]; exact IC.strain ν hν₁ν δ hδ₁ S t ht
    -- the second-order closeness at `x`
    have hV : IsVelocityStrainClose (rescaledVelocity (S.scale t) (S.stream t))
        (planarStreamVelocity ψ) (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ)
        (KE * σ) x := by
      have hKr : 0 ≤ 2 * K / r₀ * σ := by positivity
      by_cases hxr : ‖x‖ < r₀
      · refine (hexp ν hν₀ν δ hδ₀ S t ht ψ hψ x hxq hxr).mono ?_ hxq.1.le
        rw [hKEdef, add_mul]
        exact le_add_of_nonneg_right hKr
      · push Not at hxr
        have h := (IC.perturbationVelocity ν hν₁ν δ hδ₁ S t ht ψ hψ x hxq
          hxcut).isVelocityStrainClose hs hr₀ hxq.1.le hxq.2.le hxr
        refine h.mono ?_ hxq.1.le
        have e : (K * σ + K * σ) / r₀ = 2 * K / r₀ * σ := by ring
        rw [e, hKEdef, add_mul]
        exact le_add_of_nonneg_left (mul_nonneg hK₀ hσ)
    -- the near-origin bounds of `Ŵ₂` and of the nonlinear ranges with `K₁`
    have up : ∀ {a b : ℝ}, 0 ≤ b → a ≤ KG * b → a ≤ K₁ * b := fun hb h ↦
      h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
    have upN : ∀ {a b : ℝ}, 0 ≤ b → a ≤ KN * b → a ≤ K₁ * b := fun hb h ↦
      h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)
    have hx0 : 0 ≤ x 0 := hxq.1.le
    have hGx : ∀ j, |(S.finiteRankPart P D χ ν t).originJet j| ≤ K₁ ∧
        (|(S.finiteRankPart P D χ ν t).component j x| ≤ K₁ * (x 0 * ‖x‖) ∧
          |(∂[0] ((S.finiteRankPart P D χ ν t).component j)) x| ≤ K₁ * ‖x‖ ∧
          |(∂[1] ((S.finiteRankPart P D χ ν t).component j)) x| ≤ K₁ * x 0) ∧
        (|(S.finiteRankPart P D χ ν t).jetRemainder j x| ≤ K₁ * (x 0 * ‖x‖ ^ 2) ∧
          |(∂[0] ((S.finiteRankPart P D χ ν t).jetRemainder j)) x| ≤ K₁ * ‖x‖ ^ 2 ∧
          |(∂[1] ((S.finiteRankPart P D χ ν t).jetRemainder j)) x| ≤ K₁ * (x 0 * ‖x‖)) := by
      intro j
      obtain ⟨ha, hb, -⟩ := hG ν hνGν δ hδG S t ht j
      obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, -⟩ := hb x hxq hxR
      exact ⟨ha.trans (le_max_left _ _), ⟨up (by positivity) b1, up (by positivity) b2,
        up hx0 b3⟩, up (by positivity) b4, up (by positivity) b5, up (by positivity) b6⟩
    have hNx : ∀ j, |(nonlinearRange j).component j x - jetMonomial j x| ≤
        K₁ * (x 0 * ‖x‖ ^ 2) := fun j ↦ by
      have h := (hN j x hxq.2 (by linarith)).1
      rw [abs_of_pos hxq.1] at h
      exact upN (by positivity) h
    have hcoef := hS.split.continuousOn_coefficient_Icc ht.mem
    have hd : ∀ j, DifferentiableAt ℝ ((S.finiteRankPart P D χ ν t).component j) x := fun j ↦
      ((C.contDiff_duhamelSum_component ht.mem.1 hcoef j).differentiable (by norm_num)) x
    have hψx : ContDiffAt ℝ 2 ψ x :=
      hψ.contDiffOn.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hxq.2)
    -- the cancellation of the jets, `|Tᵢ(x)| ≤ M σ x₀ |x|²`, and the weight absorbs `x₀ |x|²`
    have hT := abs_velocityTermDifference_component_le hxq hψx hV hs (by positivity) hd hGx
      hNx i
    have hTM : (K * σ * (K₁ * K₁ + 5 * K₁) + 4 * (KE * σ) * K₁) = M * σ := by
      rw [hMdef]; ring
    rw [hTM] at hT
    have hw := mul_abs_le_of_abs_le hBw0 hxq hxR
      (hρ x (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hxq) hxR)
    rw [abs_of_nonneg (hρ0 x)] at hw
    calc |(velocityTermDifference (S.scale t) (S.stream t) ψ
          (S.finiteRankPart P D χ ν t)).component i x| * ρ x
        ≤ M * σ * (x 0 * ‖x‖ ^ 2) * ρ x := mul_le_mul_of_nonneg_right hT (hρ0 x)
      _ = M * σ * (x 0 * ‖x‖ ^ 2 * ρ x) := by ring
      _ ≤ M * σ * (Bw * (1 + R₀ ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg hM hσ)
      _ = K' * σ := by rw [hK'def]; ring
  -- the decaying and the growing weights are such weights
  refine ⟨hT0 (decayWeight i) (decayWeight_nonneg i) fun y hy hyR ↦ (hBd i y hy hyR).trans ?_,
    hT0 (growWeight i) (fun y ↦ (decayWeight_nonneg i y).trans (decayWeight_le_growWeight i y))
      fun y hy hyR ↦ (hBg i y hy hyR).trans ?_⟩
  · have : 0 ≤ (|y 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖y‖ ^ (-(5 / 2 : ℝ)) := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hBw i).1 this
  · have : 0 ≤ (|y 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖y‖ ^ (-(5 / 2 : ℝ)) := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hBw i).2 this

/-- **The field `finiteRankVelocity` from the two parts of the velocity expansion**: the
hypothesis of `InnerComparisons.exists_finiteRankVelocity` holds with `K₀ = K₁ + K₂` if the 3D
velocity of `ω₁` and the planar velocity of `ψ - ψ₂` are second-order close to their strain with
`K₁ σ`, and those of `ω̂₂` (the stream `φ - φ₁` and the mode stream `ψ₂`) with `K₂ σ`, near the
origin (`IsComparisonPoint.isVelocityStrainClose`). This is the form that the inner estimate
applies: `exists_onePointComparisons` and `InnerComparisons.exists_strainForcingComparison` take
the two hypotheses from `exists_isVelocityStrainClose_remainder` and
`exists_isVelocityStrainClose_finiteRankPart`. Proof: the scale is below `δ ≤ (r₀ + 1)⁻¹`, so
every point of the quadrant inside `r₀` is a comparison point, where the two parts add. -/
theorem InnerComparisons.exists_finiteRankVelocity_of_parts
    (IC : InnerComparisons P D B χ ν₂ K ν₁ γ) (hP : P.Spec) (C : Certificates P D B) (hK : 0 ≤ K)
    (hν₁ : 0 < ν₁) {K₁ K₂ ν₀ r₀ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hν₀ : 0 < ν₀) (hr₀ : 0 < r₀)
    (hrem : ∀ ν, ν₀ ≤ ν → ∀ δ, δ ≤ ν₀⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ x ∈ quadrant, ‖x‖ < r₀ →
          IsVelocityStrainClose (rescaledVelocity (S.scale t) (S.remainderStream t))
            (planarStreamVelocity fun y ↦ ψ y - S.modeStream t y)
            (rescaledStrain (S.scale t) (S.remainderStream t) -
              streamStrain fun y ↦ ψ y - S.modeStream t y) (K₁ * (δ + ν ^ (-γ))) x)
    (hmode : ∀ ν, ν₀ ≤ ν → ∀ δ, δ ≤ ν₀⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ x ∈ quadrant, ‖x‖ < r₀ →
        IsVelocityStrainClose
          (rescaledVelocity (S.scale t) fun y ↦ S.stream t y - S.remainderStream t y)
          (planarStreamVelocity (S.modeStream t))
          (rescaledStrain (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) -
            streamStrain (S.modeStream t)) (K₂ * (δ + ν ^ (-γ))) x) :
    ∃ K' ν₁', 0 ≤ K' ∧ 1 ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ i, ∀ x ∈ innerDomain ν (.decay i), ‖x‖ ≤ 2 * S.support t →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component i x| * decayWeight i x ≤
            K' * (δ + ν ^ (-γ)) ∧
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component i x| * growWeight i x ≤
            K' * (δ + ν ^ (-γ)) := by
  have hν₀' : 0 < max ν₀ (r₀ + 1) := lt_max_of_lt_left hν₀
  refine IC.exists_finiteRankVelocity hP C hK hν₁ (K₀ := K₁ + K₂) (add_nonneg hK₁ hK₂) hν₀' hr₀
    fun ν hν δ hδ S t ht ψ hψ x hx hxr ↦ ?_
  have hν0 : 0 < ν := hν₀'.trans_le hν
  have hν₀ν : ν₀ ≤ ν := (le_max_left _ _).trans hν
  have hδ₀ : δ ≤ ν₀⁻¹ := hδ.trans (inv_anti₀ hν₀ (le_max_left _ _))
  have hδr : δ ≤ (r₀ + 1)⁻¹ := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
  have hS := ht.history.toIsSupportedHistory
  -- the comparison point at `x`
  have hc : 0 < S.scale t := (hS.isSupportedRescaledStream_perturbation hP hν0 ht.mem).scale_pos
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hcδ : S.scale t < δ := by
    have h1 : S.scale t * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
    have h2 : S.scale t ≤ S.scale t * (1 + S.support t) :=
      le_mul_of_one_le_right hc.le (by linarith)
    linarith
  have hcx : S.scale t * x 1 < 1 := by
    have hx1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
    have hpos : 0 < r₀ + 1 := by positivity
    have h1 : S.scale t * (r₀ + 1) < 1 := by
      have h := hcδ.trans_le hδr
      have h2 : S.scale t * (r₀ + 1) < (r₀ + 1)⁻¹ * (r₀ + 1) := mul_lt_mul_of_pos_right h hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at h2
    nlinarith [hx.1.le, hx.2.le]
  have hEt : S.energy P χ ν t ≠ ⊤ :=
    ((le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
      ⟨ht.mem.1, le_rfl⟩).trans_lt (ht.energy_lt.trans ENNReal.ofReal_lt_top)).ne
  have hcp := hS.isComparisonPoint hP C hν0 ht.mem hEt hψ hx.2 hcx.ne
  have h := hcp.isVelocityStrainClose hψ (hS.split.modeStream t ht.mem)
    (hrem ν hν₀ν δ hδ₀ S t ht ψ hψ x hx hxr) (hmode ν hν₀ν δ hδ₀ S t ht x hx hxr)
  exact h.mono (le_of_eq (by ring)) hx.1.le

/-! ### The axis form -/

/-- **The axis weight is at most a multiple of `φ₁` on a disc**: `φ₄ ≤ B φ₁` on the quadrant
inside the radius `R`. It turns a bound in the weight `φ₁` into a bound in the axis weight
`φ₄ = ψ₁ |x₀|^{-1/2}` on a disc (`exists_finiteRankVelocityAxis`). Proof: `ψ₁ ≤ B |x|^{-12/5}`
there (the exponents of `ψ₁` are at least `-12/5`), and `|x₀|^{-1/2} |x|^{-12/5} ≤ φ₁`. -/
theorem exists_axisWeight_le_mul_decayWeight {R : ℝ} (hR : 0 ≤ R) :
    ∃ A, 0 ≤ A ∧ ∀ x ∈ quadrant, ‖x‖ ≤ R → axisWeight x ≤ A * decayWeight 0 x := by
  set c : Fin 4 → ℝ := fun k ↦ (holderWeightCoeff 0 k : ℝ)
  set e : Fin 4 → ℝ := fun k ↦ (holderWeightExponent 0 k : ℝ)
  have he : ∀ k ∈ (Finset.univ : Finset (Fin 4)), -(12 / 5 : ℝ) ≤ e k := by
    intro k _
    fin_cases k <;> norm_num [e, holderWeightExponent]
  set A := ∑ k, |c k| * R ^ (e k + 12 / 5) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨A, hA0, fun x hx hxR ↦ ?_⟩
  have hx0 := Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hx
  have hψ : holderWeight 0 x ≤ A * ‖x‖ ^ (-(12 / 5) : ℝ) := by
    have h := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le (a := 12 / 5) Finset.univ c e he hx0
      hxR
    exact (le_abs_self _).trans (by simpa [holderWeight] using h)
  have ha : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hφ : |x 0| ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) ≤ decayWeight 0 x :=
    rpow_mul_rpow_le_decayWeight_zero x
  calc axisWeight x = holderWeight 0 x * |x 0| ^ (-(1 / 2) : ℝ) := rfl
    _ ≤ A * ‖x‖ ^ (-(12 / 5) : ℝ) * |x 0| ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_right hψ ha
    _ = A * (|x 0| ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ)) := by ring
    _ ≤ A * decayWeight 0 x := mul_le_mul_of_nonneg_left hφ hA0

/-- **The axis form of the velocity comparison on `Ŵ₂`** (the field `finiteRankVelocityAxis` of
`OnePointComparisons`) from its decaying-weight form at the vorticity component (the field
`finiteRankVelocity`, of which only the `φ₁` bound of the vorticity is used), with the constant
`A K` and the same threshold. `exists_onePointComparisons` applies it to the field
`finiteRankVelocity`. Proof: the difference vanishes on the quadrant beyond `finiteRankRadius B`,
and inside that disc `φ₄ ≤ A φ₁` (`exists_axisWeight_le_mul_decayWeight`). -/
theorem exists_finiteRankVelocityAxis (C : Certificates P D B) (hK : 0 ≤ K) (hν₁ : 0 ≤ ν₁)
    (hfv : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ x ∈ quadrant, ‖x‖ ≤ 2 * S.support t →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).omega x| * decayWeight 0 x ≤ K * (δ + ν ^ (-γ))) :
    ∃ K', 0 ≤ K' ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ x ∈ quadrant, ‖x‖ ≤ 2 * S.support t →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).omega x| * axisWeight x ≤ K' * (δ + ν ^ (-γ)) := by
  have hR : 0 ≤ finiteRankRadius B := (by norm_num : (0 : ℝ) ≤ 20).trans (le_max_right _ _)
  obtain ⟨A, hA0, hA⟩ := exists_axisWeight_le_mul_decayWeight hR
  refine ⟨A * K, mul_nonneg hA0 hK, fun ν hν δ hδ S t ht ψ hψ x hx hxS ↦ ?_⟩
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hσ : 0 ≤ δ + ν ^ (-γ) := add_nonneg hδ0.le (Real.rpow_nonneg (hν₁.trans hν) _)
  by_cases hxR : finiteRankRadius B < ‖x‖
  · have h0 := velocityTermDifference_duhamelSum_component_eq_zero C
      (a := S.coefficient P D χ ν) ht.mem.1 (S.scale t)
      (S.stream t) ψ 0 hx.2 hxR
    rw [PerturbationState.component_zero] at h0
    rw [SplitHistory.finiteRankPart, h0, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hA0 hK) hσ
  · push Not at hxR
    have h := hfv ν hν δ hδ S t ht ψ hψ x hx hxS
    calc _ ≤ |(velocityTermDifference (S.scale t) (S.stream t) ψ
            (S.finiteRankPart P D χ ν t)).omega x| * (A * decayWeight 0 x) :=
          mul_le_mul_of_nonneg_left (hA x hx hxR) (abs_nonneg _)
      _ = A * (|(velocityTermDifference (S.scale t) (S.stream t) ψ
            (S.finiteRankPart P D χ ν t)).omega x| * decayWeight 0 x) := by ring
      _ ≤ A * (K * (δ + ν ^ (-γ))) := mul_le_mul_of_nonneg_left h hA0
      _ = A * K * (δ + ν ^ (-γ)) := by ring

end Euler.BoundaryBlowup
