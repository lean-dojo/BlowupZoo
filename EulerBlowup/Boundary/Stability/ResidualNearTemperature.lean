/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualNearProfile

/-!
# The temperature brackets near the origin

## Motivation

After the jets are removed, the temperature components of the residual difference near the
origin contain three brackets of derivatives of the profile temperature `θ̄`. To which order do
they vanish at the origin, using only the four derivatives that `P.Spec` gives? (step 4 of the
Euler outline, the comparison of Part I, Section 6.4.5; question `bb-euler`)

## The idea

The `η` and `ξ` components of the Boussinesq strain range of the temperature minus their jets,
`∂ₓθ̄ - x₀ ∂ₓ∂ₓθ̄ + x₁ ∂ₓ∂ᵧθ̄ - L x₀x₁` and `3 ∂ᵧθ̄ - x₀ ∂ᵧ∂ₓθ̄ + x₁ ∂ᵧ∂ᵧθ̄ - (L/2) x₀²`,
`L = θ̄_xxy(0)`, have near bounds of order `5/2`, and `∂ₓθ̄ - θ̄_xx(0) x₀` of order `3/2`
(`FrozenProfile.Spec.exists_isNearBound_temperatureBrackets`): they vanish on the vertical axis,
and their gradients are `O(|x|²)` by the parities of the derivatives of `θ̄`, the vanishing of its
vertical derivatives on the axis, the limits of the third derivatives at the origin and the
bounded fourth derivatives; no fifth derivative enters.

## Main results

* `FrozenProfile.Spec.exists_isNearBound_temperatureBrackets`: the two brackets of the strain
  range have near bounds of order `5/2`, and `∂ₓθ̄ - θ̄_xx(0) x₀` of order `3/2` (all profiles
  with `P.Spec`).
* `FrozenProfile.Spec.tendsto_third_temperature`: the limits of `∂ₓ∂ₓ∂ᵧθ̄` and `∂ᵧ∂ₓ∂ₓθ̄` at the
  origin are `θ̄_xxy(0)` (all profiles with `P.Spec`).

## Relations

The bounds, the parities and the vanishing on the axis of the derivatives of the profile are
`FrozenProfile.Spec.exists_near_word_facts`, `FrozenProfile.Spec.iteratedPartialDeriv_axis` and
`FrozenProfile.Spec.iteratedPartialDeriv_temperature_axis` (`ResidualNearProfile.lean`). The
near bounds are those of `NearBounds.lean`, with the tools of `ResidualNearTools.lean`.

`ResidualNear.lean` and `FiniteRankNonlocalNear.lean` use the brackets for the temperature
components near the origin.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constant is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.5.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_add partialDeriv_const partialDeriv_coord partialDeriv_mul partialDeriv_sub)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The temperature brackets -/

section TemperatureBrackets

variable {P : FrozenProfile}

private theorem abs_coord_mul_le {a t B : ℝ} (ht : 0 ≤ t) (h : |a| ≤ B) : |t * a| ≤ B * t := by
  rw [abs_mul, abs_of_nonneg ht, mul_comm]; exact mul_le_mul_of_nonneg_right h ht

/-- The limits of the third derivatives `∂ₓ∂ₓ∂ᵧθ̄`, `∂ᵧ∂ₓ∂ₓθ̄` at the origin are `θ̄_xxy(0)`, the
limit of `∂ₓ∂ᵧ∂ₓθ̄`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.tendsto_third_temperature
    (hP : P.Spec) :
    Tendsto (∂[0] (∂[0] (∂[1] P.temperature))) (𝓝[upperHalfPlane] 0)
        (𝓝 (mixedDerivAtOrigin P.state.eta)) ∧
      Tendsto (∂[1] (∂[0] (∂[0] P.temperature))) (𝓝[upperHalfPlane] 0)
        (𝓝 (mixedDerivAtOrigin P.state.eta)) := by
  have h := hP.tendsto_mixedDeriv_eta
  have e1 : EqOn (∂[0] (∂[1] P.temperature)) (∂[1] (∂[0] P.temperature)) upperHalfPlane :=
    fun z hz ↦ hP.partialDeriv_comm_temperature hz [] (by simp)
  have e2 : EqOn (∂[0] (∂[0] (∂[1] P.temperature))) (∂[0] (∂[1] (∂[0] P.temperature)))
      upperHalfPlane := PDE.eqOn_partialDeriv isOpen_upperHalfPlane e1 0
  have e3 : EqOn (∂[1] (∂[0] (∂[0] P.temperature))) (∂[0] (∂[1] (∂[0] P.temperature)))
      upperHalfPlane := fun z hz ↦ (hP.partialDeriv_comm_temperature hz [0] (by simp)).symm
  exact ⟨h.congr' (eventuallyEq_nhdsWithin_of_eqOn e2.symm),
    h.congr' (eventuallyEq_nhdsWithin_of_eqOn e3.symm)⟩

/-- The third derivatives `∂ₓ∂ᵧ∂ₓθ̄`, `∂ₓ∂ₓ∂ᵧθ̄`, `∂ᵧ∂ₓ∂ₓθ̄` are within `C |x|` of `θ̄_xxy(0)`
near the origin. -/
private theorem temperatureBrackets_lim (hP : P.Spec) {C : ℝ}
    (hf : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
      (∀ w : List (Fin 2), w.length ≤ 3 → |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 4 → |PDE.iteratedPartialDeriv w P.temperature x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.vorticity) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.vorticity) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.temperature) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.temperature) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 → Even (w.count 0) →
        |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C * x 0) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 → Odd (w.count 0) →
        |PDE.iteratedPartialDeriv w P.temperature x| ≤ C * x 0) ∧
      (∀ k ≤ 3, |PDE.iteratedPartialDeriv (List.replicate k 1) P.temperature x| ≤ C * x 0)) :
    ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |(∂[0] (∂[1] (∂[0] P.temperature))) y - mixedDerivAtOrigin P.state.eta| ≤ C * ‖y‖ ∧
      |(∂[0] (∂[0] (∂[1] P.temperature))) y - mixedDerivAtOrigin P.state.eta| ≤ C * ‖y‖ ∧
      |(∂[1] (∂[0] (∂[0] P.temperature))) y - mixedDerivAtOrigin P.state.eta| ≤ C * ‖y‖ := by
  obtain ⟨hl001, hl100⟩ := hP.tendsto_third_temperature
  set L := mixedDerivAtOrigin P.state.eta
  set θ := P.temperature
  intro y a0 a1 a2
  refine ⟨abs_sub_le_of_tendsto (g := ∂[0] (∂[1] (∂[0] θ)))
    (fun z b0 b1 b2 ↦ ((hf z b0 b1 b2).2.2.2.1 [0, 1, 0] (by simp)).1)
    (fun z b0 b1 b2 ↦ ((hf z b0 b1 b2).2.2.2.1 [0, 1, 0] (by simp)).2)
    hP.tendsto_mixedDeriv_eta a0 a1 a2,
    abs_sub_le_of_tendsto (g := ∂[0] (∂[0] (∂[1] θ)))
    (fun z b0 b1 b2 ↦ ((hf z b0 b1 b2).2.2.2.1 [0, 0, 1] (by simp)).1)
    (fun z b0 b1 b2 ↦ ((hf z b0 b1 b2).2.2.2.1 [0, 0, 1] (by simp)).2) hl001 a0 a1 a2,
    abs_sub_le_of_tendsto (g := ∂[1] (∂[0] (∂[0] θ)))
    (fun z b0 b1 b2 ↦ ((hf z b0 b1 b2).2.2.2.1 [1, 0, 0] (by simp)).1)
    (fun z b0 b1 b2 ↦ ((hf z b0 b1 b2).2.2.2.1 [1, 0, 0] (by simp)).2) hl100 a0 a1 a2⟩

/-- The derivatives of `θ̄` of order at most `3` are differentiable near the origin. -/
private theorem temperatureBrackets_pt {C : ℝ}
    (hf : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
      (∀ w : List (Fin 2), w.length ≤ 3 → |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 4 → |PDE.iteratedPartialDeriv w P.temperature x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.vorticity) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.vorticity) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.temperature) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.temperature) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 → Even (w.count 0) →
        |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C * x 0) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 → Odd (w.count 0) →
        |PDE.iteratedPartialDeriv w P.temperature x| ≤ C * x 0) ∧
      (∀ k ≤ 3, |PDE.iteratedPartialDeriv (List.replicate k 1) P.temperature x| ≤ C * x 0)) :
    ∀ z : ℝ^2, 0 ≤ z 0 → 0 < z 1 → ‖z‖ ≤ 3 / 2 →
      DifferentiableAt ℝ (∂[0] P.temperature) z ∧
      DifferentiableAt ℝ (∂[1] P.temperature) z ∧
      DifferentiableAt ℝ (∂[0] (∂[0] P.temperature)) z ∧
      DifferentiableAt ℝ (∂[0] (∂[1] P.temperature)) z ∧
      DifferentiableAt ℝ (∂[1] (∂[0] P.temperature)) z ∧
      DifferentiableAt ℝ (∂[1] (∂[1] P.temperature)) z ∧
      DifferentiableAt ℝ (∂[1] (∂[0] (∂[0] P.temperature))) z ∧
      DifferentiableAt ℝ (∂[1] (∂[0] (∂[1] P.temperature))) z ∧
      DifferentiableAt ℝ (∂[0] (∂[1] (∂[0] P.temperature))) z ∧
      DifferentiableAt ℝ (∂[0] (∂[1] (∂[1] P.temperature))) z ∧
      DifferentiableAt ℝ (∂[1] (∂[1] (∂[0] P.temperature))) z ∧
      DifferentiableAt ℝ (∂[1] (∂[1] (∂[1] P.temperature))) z := by
  set θ := P.temperature
  intro z b0 b1 b2
  obtain ⟨-, -, -, hd, -⟩ := hf z b0 b1 b2
  exact ⟨(hd [0] (by simp)).1, (hd [1] (by simp)).1, (hd [0, 0] (by simp)).1,
    (hd [0, 1] (by simp)).1, (hd [1, 0] (by simp)).1, (hd [1, 1] (by simp)).1,
    (hd [1, 0, 0] (by simp)).1, (hd [1, 0, 1] (by simp)).1, (hd [0, 1, 0] (by simp)).1,
    (hd [0, 1, 1] (by simp)).1, (hd [1, 1, 0] (by simp)).1, (hd [1, 1, 1] (by simp)).1⟩

/-- The `∂ᵧ` of the `η` bracket is at most `10 C |x| x₀` near the origin. -/
private theorem temperatureBrackets_A1 (hP : P.Spec) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
      (∀ w : List (Fin 2), w.length ≤ 3 → |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 4 → |PDE.iteratedPartialDeriv w P.temperature x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.vorticity) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.vorticity) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.temperature) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.temperature) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 → Even (w.count 0) →
        |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C * x 0) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 → Odd (w.count 0) →
        |PDE.iteratedPartialDeriv w P.temperature x| ≤ C * x 0) ∧
      (∀ k ≤ 3, |PDE.iteratedPartialDeriv (List.replicate k 1) P.temperature x| ≤ C * x 0)) :
    ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |(∂[1] (∂[0] P.temperature)) y + (∂[0] (∂[1] P.temperature)) y -
        y 0 * (∂[1] (∂[0] (∂[0] P.temperature))) y + y 1 * (∂[1] (∂[0] (∂[1] P.temperature))) y -
        y 0 * mixedDerivAtOrigin P.state.eta| ≤ 10 * C * ‖y‖ ^ (1 : ℝ) * y 0 := by
  have hpt := temperatureBrackets_pt hf
  have hlim := temperatureBrackets_lim hP hf
  set L := mixedDerivAtOrigin P.state.eta
  set θ := P.temperature
  set A1 : ℝ^2 → ℝ := fun z ↦ (∂[1] (∂[0] θ)) z + (∂[0] (∂[1] θ)) z -
    z 0 * (∂[1] (∂[0] (∂[0] θ))) z + z 1 * (∂[1] (∂[0] (∂[1] θ))) z - z 0 * L with hA1
  intro y a0 a1 a2
  change |A1 y| ≤ _
  refine abs_le_mul_of_axis_of_partialDeriv (g := A1) (K := 10 * C) (by positivity) zero_le_one
    (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 _ ↦ ?_) a0 a1 a2
  · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
    have c0 := differentiableAt_apply_coord 0 z
    have c1 := differentiableAt_apply_coord 1 z
    rw [hA1]; fun_prop
  · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
    have c0 := differentiableAt_apply_coord 0 z
    have c1 := differentiableAt_apply_coord 1 z
    obtain ⟨-, hθ4, -, -, -, hθax, -⟩ := hf z b0 b1 b2
    obtain ⟨l010, l001, l100⟩ := hlim z b0 b1 b2
    have e0 : (∂[0] A1) z = ((∂[0] (∂[1] (∂[0] θ))) z - L) + ((∂[0] (∂[0] (∂[1] θ))) z - L) -
        ((∂[1] (∂[0] (∂[0] θ))) z - L) - z 0 * (∂[0] (∂[1] (∂[0] (∂[0] θ)))) z +
        z 1 * (∂[0] (∂[1] (∂[0] (∂[1] θ)))) z := by
      rw [hA1]
      simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
        partialDeriv_coord, partialDeriv_const]
      simp
      ring
    have e1 : (∂[1] A1) z = (∂[1] (∂[1] (∂[0] θ))) z + 2 * (∂[1] (∂[0] (∂[1] θ))) z -
        z 0 * (∂[1] (∂[1] (∂[0] (∂[0] θ)))) z + z 1 * (∂[1] (∂[1] (∂[0] (∂[1] θ)))) z := by
      rw [hA1]
      simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
        partialDeriv_coord, partialDeriv_const]
      simp
      ring
    have p1 : |z 0 * (∂[0] (∂[1] (∂[0] (∂[0] θ)))) z| ≤ C * z 0 :=
      abs_coord_mul_le b0 (hθ4 [0, 1, 0, 0] (by simp))
    have p2 : |z 1 * (∂[0] (∂[1] (∂[0] (∂[1] θ)))) z| ≤ C * z 1 :=
      abs_coord_mul_le b1.le (hθ4 [0, 1, 0, 1] (by simp))
    have p3 : |z 0 * (∂[1] (∂[1] (∂[0] (∂[0] θ)))) z| ≤ C * z 0 :=
      abs_coord_mul_le b0 (hθ4 [1, 1, 0, 0] (by simp))
    have p4 : |z 1 * (∂[1] (∂[1] (∂[0] (∂[1] θ)))) z| ≤ C * z 1 :=
      abs_coord_mul_le b1.le (hθ4 [1, 1, 0, 1] (by simp))
    have t110 : |(∂[1] (∂[1] (∂[0] θ))) z| ≤ C * z 0 := hθax [1, 1, 0] (by simp) (by decide)
    have t101 : |(∂[1] (∂[0] (∂[1] θ))) z| ≤ C * z 0 := hθax [1, 0, 1] (by simp) (by decide)
    have hz0 := apply_le_norm_of_nonneg (j := 0) b0
    have hz1 := apply_le_norm_of_nonneg (j := 1) b1.le
    rw [e0, e1, Real.rpow_one]
    have k0 : C * z 0 ≤ C * ‖z‖ := mul_le_mul_of_nonneg_left hz0 hC
    have k1 : C * z 1 ≤ C * ‖z‖ := mul_le_mul_of_nonneg_left hz1 hC
    have q0 : |((∂[0] (∂[1] (∂[0] θ))) z - L) + ((∂[0] (∂[0] (∂[1] θ))) z - L) -
        ((∂[1] (∂[0] (∂[0] θ))) z - L) - z 0 * (∂[0] (∂[1] (∂[0] (∂[0] θ)))) z +
        z 1 * (∂[0] (∂[1] (∂[0] (∂[1] θ)))) z| ≤ 5 * C * ‖z‖ := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 l010).1, (abs_le.1 l010).2, (abs_le.1 l001).1,
        (abs_le.1 l001).2, (abs_le.1 l100).1, (abs_le.1 l100).2, (abs_le.1 p1).1,
        (abs_le.1 p1).2, (abs_le.1 p2).1, (abs_le.1 p2).2]
    have q1 : |(∂[1] (∂[1] (∂[0] θ))) z + 2 * (∂[1] (∂[0] (∂[1] θ))) z -
        z 0 * (∂[1] (∂[1] (∂[0] (∂[0] θ)))) z + z 1 * (∂[1] (∂[1] (∂[0] (∂[1] θ)))) z| ≤
        5 * C * ‖z‖ := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 t110).1, (abs_le.1 t110).2, (abs_le.1 t101).1,
        (abs_le.1 t101).2, (abs_le.1 p3).1, (abs_le.1 p3).2, (abs_le.1 p4).1, (abs_le.1 p4).2]
    linarith
  · have h10 : (∂[1] (∂[0] θ)) z = 0 :=
      (hP.iteratedPartialDeriv_axis [1, 0] (by simp) b0 b1).2 (by decide)
    have h01 : (∂[0] (∂[1] θ)) z = 0 :=
      (hP.iteratedPartialDeriv_axis [0, 1] (by simp) b0 b1).2 (by decide)
    have h101 : (∂[1] (∂[0] (∂[1] θ))) z = 0 :=
      (hP.iteratedPartialDeriv_axis [1, 0, 1] (by simp) b0 b1).2 (by decide)
    rw [hA1]
    simp only [h10, h01, h101, b0]
    ring

/-- The `∂ₓ` of the `ξ` bracket is at most `14 C |x| x₀` near the origin. -/
private theorem temperatureBrackets_A2 (hP : P.Spec) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
      (∀ w : List (Fin 2), w.length ≤ 3 → |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 4 → |PDE.iteratedPartialDeriv w P.temperature x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.vorticity) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.vorticity) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.temperature) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.temperature) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 → Even (w.count 0) →
        |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C * x 0) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 → Odd (w.count 0) →
        |PDE.iteratedPartialDeriv w P.temperature x| ≤ C * x 0) ∧
      (∀ k ≤ 3, |PDE.iteratedPartialDeriv (List.replicate k 1) P.temperature x| ≤ C * x 0)) :
    ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |3 * (∂[0] (∂[1] P.temperature)) y - (∂[1] (∂[0] P.temperature)) y -
        y 0 * (∂[0] (∂[1] (∂[0] P.temperature))) y + y 1 * (∂[0] (∂[1] (∂[1] P.temperature))) y -
        y 0 * mixedDerivAtOrigin P.state.eta| ≤ 14 * C * ‖y‖ ^ (1 : ℝ) * y 0 := by
  have hpt := temperatureBrackets_pt hf
  have hlim := temperatureBrackets_lim hP hf
  set L := mixedDerivAtOrigin P.state.eta
  set θ := P.temperature
  set A2 : ℝ^2 → ℝ := fun z ↦ 3 * (∂[0] (∂[1] θ)) z - (∂[1] (∂[0] θ)) z -
    z 0 * (∂[0] (∂[1] (∂[0] θ))) z + z 1 * (∂[0] (∂[1] (∂[1] θ))) z - z 0 * L with hA2
  intro y a0 a1 a2
  change |A2 y| ≤ _
  refine abs_le_mul_of_axis_of_partialDeriv (g := A2) (K := 14 * C) (by positivity) zero_le_one
    (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 _ ↦ ?_) a0 a1 a2
  · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
    have c0 := differentiableAt_apply_coord 0 z
    have c1 := differentiableAt_apply_coord 1 z
    rw [hA2]; fun_prop
  · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
    have c0 := differentiableAt_apply_coord 0 z
    have c1 := differentiableAt_apply_coord 1 z
    obtain ⟨-, hθ4, -, -, -, hθax, -⟩ := hf z b0 b1 b2
    obtain ⟨l010, l001, -⟩ := hlim z b0 b1 b2
    have e0 : (∂[0] A2) z = 3 * ((∂[0] (∂[0] (∂[1] θ))) z - L) -
        2 * ((∂[0] (∂[1] (∂[0] θ))) z - L) - z 0 * (∂[0] (∂[0] (∂[1] (∂[0] θ)))) z +
        z 1 * (∂[0] (∂[0] (∂[1] (∂[1] θ)))) z := by
      rw [hA2]
      simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
        partialDeriv_coord, partialDeriv_const]
      simp
      ring
    have e1 : (∂[1] A2) z = 3 * (∂[1] (∂[0] (∂[1] θ))) z - (∂[1] (∂[1] (∂[0] θ))) z -
        z 0 * (∂[1] (∂[0] (∂[1] (∂[0] θ)))) z + (∂[0] (∂[1] (∂[1] θ))) z +
        z 1 * (∂[1] (∂[0] (∂[1] (∂[1] θ)))) z := by
      rw [hA2]
      simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
        partialDeriv_coord, partialDeriv_const]
      simp
      ring
    have p1 : |z 0 * (∂[0] (∂[0] (∂[1] (∂[0] θ)))) z| ≤ C * z 0 :=
      abs_coord_mul_le b0 (hθ4 [0, 0, 1, 0] (by simp))
    have p2 : |z 1 * (∂[0] (∂[0] (∂[1] (∂[1] θ)))) z| ≤ C * z 1 :=
      abs_coord_mul_le b1.le (hθ4 [0, 0, 1, 1] (by simp))
    have p3 : |z 0 * (∂[1] (∂[0] (∂[1] (∂[0] θ)))) z| ≤ C * z 0 :=
      abs_coord_mul_le b0 (hθ4 [1, 0, 1, 0] (by simp))
    have p4 : |z 1 * (∂[1] (∂[0] (∂[1] (∂[1] θ)))) z| ≤ C * z 1 :=
      abs_coord_mul_le b1.le (hθ4 [1, 0, 1, 1] (by simp))
    have t110 : |(∂[1] (∂[1] (∂[0] θ))) z| ≤ C * z 0 := hθax [1, 1, 0] (by simp) (by decide)
    have t101 : |(∂[1] (∂[0] (∂[1] θ))) z| ≤ C * z 0 := hθax [1, 0, 1] (by simp) (by decide)
    have t011 : |(∂[0] (∂[1] (∂[1] θ))) z| ≤ C * z 0 := hθax [0, 1, 1] (by simp) (by decide)
    have hz0 := apply_le_norm_of_nonneg (j := 0) b0
    have hz1 := apply_le_norm_of_nonneg (j := 1) b1.le
    have k0 : C * z 0 ≤ C * ‖z‖ := mul_le_mul_of_nonneg_left hz0 hC
    have k1 : C * z 1 ≤ C * ‖z‖ := mul_le_mul_of_nonneg_left hz1 hC
    rw [e0, e1, Real.rpow_one]
    have q0 : |3 * ((∂[0] (∂[0] (∂[1] θ))) z - L) - 2 * ((∂[0] (∂[1] (∂[0] θ))) z - L) -
        z 0 * (∂[0] (∂[0] (∂[1] (∂[0] θ)))) z + z 1 * (∂[0] (∂[0] (∂[1] (∂[1] θ)))) z| ≤
        7 * C * ‖z‖ := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 l010).1, (abs_le.1 l010).2, (abs_le.1 l001).1,
        (abs_le.1 l001).2, (abs_le.1 p1).1, (abs_le.1 p1).2, (abs_le.1 p2).1, (abs_le.1 p2).2]
    have q1 : |3 * (∂[1] (∂[0] (∂[1] θ))) z - (∂[1] (∂[1] (∂[0] θ))) z -
        z 0 * (∂[1] (∂[0] (∂[1] (∂[0] θ)))) z + (∂[0] (∂[1] (∂[1] θ))) z +
        z 1 * (∂[1] (∂[0] (∂[1] (∂[1] θ)))) z| ≤ 7 * C * ‖z‖ := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 t110).1, (abs_le.1 t110).2, (abs_le.1 t101).1,
        (abs_le.1 t101).2, (abs_le.1 t011).1, (abs_le.1 t011).2, (abs_le.1 p3).1,
        (abs_le.1 p3).2, (abs_le.1 p4).1, (abs_le.1 p4).2]
    linarith
  · have h10 : (∂[1] (∂[0] θ)) z = 0 :=
      (hP.iteratedPartialDeriv_axis [1, 0] (by simp) b0 b1).2 (by decide)
    have h01 : (∂[0] (∂[1] θ)) z = 0 :=
      (hP.iteratedPartialDeriv_axis [0, 1] (by simp) b0 b1).2 (by decide)
    have h011 : (∂[0] (∂[1] (∂[1] θ))) z = 0 :=
      (hP.iteratedPartialDeriv_axis [0, 1, 1] (by simp) b0 b1).2 (by decide)
    rw [hA2]
    simp only [h10, h01, h011, b0]
    ring

/-- The `∂ᵧ` of the `ξ` bracket is at most `14 C |x| x₀` near the origin. -/
private theorem temperatureBrackets_A3 (hP : P.Spec) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
      (∀ w : List (Fin 2), w.length ≤ 3 → |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 4 → |PDE.iteratedPartialDeriv w P.temperature x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.vorticity) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.vorticity) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 →
        DifferentiableAt ℝ (PDE.iteratedPartialDeriv w P.temperature) x ∧
          ‖fderiv ℝ (PDE.iteratedPartialDeriv w P.temperature) x‖ ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ 2 → Even (w.count 0) →
        |PDE.iteratedPartialDeriv w P.vorticity x| ≤ C * x 0) ∧
      (∀ w : List (Fin 2), w.length ≤ 3 → Odd (w.count 0) →
        |PDE.iteratedPartialDeriv w P.temperature x| ≤ C * x 0) ∧
      (∀ k ≤ 3, |PDE.iteratedPartialDeriv (List.replicate k 1) P.temperature x| ≤ C * x 0)) :
    ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |4 * (∂[1] (∂[1] P.temperature)) y - y 0 * (∂[1] (∂[1] (∂[0] P.temperature))) y +
        y 1 * (∂[1] (∂[1] (∂[1] P.temperature))) y| ≤ 14 * C * ‖y‖ ^ (1 : ℝ) * y 0 := by
  have hpt := temperatureBrackets_pt hf
  set L := mixedDerivAtOrigin P.state.eta
  set θ := P.temperature
  set A3 : ℝ^2 → ℝ := fun z ↦ 4 * (∂[1] (∂[1] θ)) z - z 0 * (∂[1] (∂[1] (∂[0] θ))) z +
    z 1 * (∂[1] (∂[1] (∂[1] θ))) z with hA3
  intro y a0 a1 a2
  change |A3 y| ≤ _
  refine abs_le_mul_of_axis_of_partialDeriv (g := A3) (K := 14 * C) (by positivity) zero_le_one
    (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 _ ↦ ?_) a0 a1 a2
  · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
    have c0 := differentiableAt_apply_coord 0 z
    have c1 := differentiableAt_apply_coord 1 z
    rw [hA3]; fun_prop
  · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
    have c0 := differentiableAt_apply_coord 0 z
    have c1 := differentiableAt_apply_coord 1 z
    obtain ⟨-, hθ4, -, -, -, hθax, hθrep⟩ := hf z b0 b1 b2
    have e0 : (∂[0] A3) z = 4 * (∂[0] (∂[1] (∂[1] θ))) z - (∂[1] (∂[1] (∂[0] θ))) z -
        z 0 * (∂[0] (∂[1] (∂[1] (∂[0] θ)))) z + z 1 * (∂[0] (∂[1] (∂[1] (∂[1] θ)))) z := by
      rw [hA3]
      simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
        partialDeriv_coord, partialDeriv_const]
      simp
      ring
    have e1 : (∂[1] A3) z = 5 * (∂[1] (∂[1] (∂[1] θ))) z -
        z 0 * (∂[1] (∂[1] (∂[1] (∂[0] θ)))) z + z 1 * (∂[1] (∂[1] (∂[1] (∂[1] θ)))) z := by
      rw [hA3]
      simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
        partialDeriv_coord, partialDeriv_const]
      simp
      ring
    have p1 : |z 0 * (∂[0] (∂[1] (∂[1] (∂[0] θ)))) z| ≤ C * z 0 :=
      abs_coord_mul_le b0 (hθ4 [0, 1, 1, 0] (by simp))
    have p2 : |z 1 * (∂[0] (∂[1] (∂[1] (∂[1] θ)))) z| ≤ C * z 1 :=
      abs_coord_mul_le b1.le (hθ4 [0, 1, 1, 1] (by simp))
    have p3 : |z 0 * (∂[1] (∂[1] (∂[1] (∂[0] θ)))) z| ≤ C * z 0 :=
      abs_coord_mul_le b0 (hθ4 [1, 1, 1, 0] (by simp))
    have p4 : |z 1 * (∂[1] (∂[1] (∂[1] (∂[1] θ)))) z| ≤ C * z 1 :=
      abs_coord_mul_le b1.le (hθ4 [1, 1, 1, 1] (by simp))
    have t110 : |(∂[1] (∂[1] (∂[0] θ))) z| ≤ C * z 0 := hθax [1, 1, 0] (by simp) (by decide)
    have t011 : |(∂[0] (∂[1] (∂[1] θ))) z| ≤ C * z 0 := hθax [0, 1, 1] (by simp) (by decide)
    have t111 : |(∂[1] (∂[1] (∂[1] θ))) z| ≤ C * z 0 := hθrep 3 le_rfl
    have hz0 := apply_le_norm_of_nonneg (j := 0) b0
    have hz1 := apply_le_norm_of_nonneg (j := 1) b1.le
    have k0 : C * z 0 ≤ C * ‖z‖ := mul_le_mul_of_nonneg_left hz0 hC
    have k1 : C * z 1 ≤ C * ‖z‖ := mul_le_mul_of_nonneg_left hz1 hC
    rw [e0, e1, Real.rpow_one]
    have q0 : |4 * (∂[0] (∂[1] (∂[1] θ))) z - (∂[1] (∂[1] (∂[0] θ))) z -
        z 0 * (∂[0] (∂[1] (∂[1] (∂[0] θ)))) z + z 1 * (∂[0] (∂[1] (∂[1] (∂[1] θ)))) z| ≤
        7 * C * ‖z‖ := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 t110).1, (abs_le.1 t110).2, (abs_le.1 t011).1,
        (abs_le.1 t011).2, (abs_le.1 p1).1, (abs_le.1 p1).2, (abs_le.1 p2).1, (abs_le.1 p2).2]
    have q1 : |5 * (∂[1] (∂[1] (∂[1] θ))) z - z 0 * (∂[1] (∂[1] (∂[1] (∂[0] θ)))) z +
        z 1 * (∂[1] (∂[1] (∂[1] (∂[1] θ)))) z| ≤ 7 * C * ‖z‖ := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 t111).1, (abs_le.1 t111).2, (abs_le.1 p3).1,
        (abs_le.1 p3).2, (abs_le.1 p4).1, (abs_le.1 p4).2]
    linarith
  · have h11 : (∂[1] (∂[1] θ)) z = 0 :=
      hP.iteratedPartialDeriv_temperature_axis 2 (by norm_num) b0 b1
    have h111 : (∂[1] (∂[1] (∂[1] θ))) z = 0 :=
      hP.iteratedPartialDeriv_temperature_axis 3 (by norm_num) b0 b1
    rw [hA3]
    simp only [h11, h111, b0]
    ring

/-- **The temperature brackets of the residual near the origin**, with `L = θ̄_xxy(0)`:
`∂ₓθ̄ - x₀ ∂ₓ∂ₓθ̄ + x₁ ∂ₓ∂ᵧθ̄ - L x₀x₁` and `3 ∂ᵧθ̄ - x₀ ∂ᵧ∂ₓθ̄ + x₁ ∂ᵧ∂ᵧθ̄ - (L/2) x₀²` (the
`η` and `ξ` components of the strain range minus their jets) have near bounds of order `5/2`,
and `∂ₓθ̄ - θ̄_xx(0) x₀` of order `3/2`: all vanish on the vertical axis, and their gradients are
`O(|x|²)` (resp. `O(|x|)`) by the parities of `∂ʷθ̄`, the vanishing of `∂ᵧᵏθ̄` on the axis and the
bounded fourth derivatives. These are the profile factors that multiply the strain difference
in the temperature components of the residual near the origin. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_isNearBound_temperatureBrackets
    (hP : P.Spec) : ∃ C, 0 ≤ C ∧
      IsNearBound (5 / 2) C (fun y ↦ (∂[0] P.temperature) y -
        y 0 * (∂[0] (∂[0] P.temperature)) y + y 1 * (∂[0] (∂[1] P.temperature)) y -
        y 0 * (y 1 * mixedDerivAtOrigin P.state.eta)) ∧
      IsNearBound (5 / 2) C (fun y ↦ 3 * (∂[1] P.temperature) y -
        y 0 * (∂[1] (∂[0] P.temperature)) y + y 1 * (∂[1] (∂[1] P.temperature)) y -
        y 0 * (y 0 * (mixedDerivAtOrigin P.state.eta / 2))) ∧
      IsNearBound (3 / 2) C (fun y ↦ (∂[0] P.temperature) y -
        y 0 * xxDerivAtOrigin P.temperature) := by
  obtain ⟨C, hC, hf⟩ := hP.exists_near_word_facts
  have hlim := temperatureBrackets_lim hP hf
  have hpt := temperatureBrackets_pt hf
  set L := mixedDerivAtOrigin P.state.eta with hL
  set θ := P.temperature with hθ
  -- the auxiliary function of `∂ᵧ` of the `η` bracket
  set A1 : ℝ^2 → ℝ := fun z ↦ (∂[1] (∂[0] θ)) z + (∂[0] (∂[1] θ)) z -
    z 0 * (∂[1] (∂[0] (∂[0] θ))) z + z 1 * (∂[1] (∂[0] (∂[1] θ))) z - z 0 * L with hA1
  have bA1 : ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |A1 y| ≤ 10 * C * ‖y‖ ^ (1 : ℝ) * y 0 := temperatureBrackets_A1 hP hC hf
  -- the auxiliary functions of the `ξ` bracket
  set A2 : ℝ^2 → ℝ := fun z ↦ 3 * (∂[0] (∂[1] θ)) z - (∂[1] (∂[0] θ)) z -
    z 0 * (∂[0] (∂[1] (∂[0] θ))) z + z 1 * (∂[0] (∂[1] (∂[1] θ))) z - z 0 * L with hA2
  set A3 : ℝ^2 → ℝ := fun z ↦ 4 * (∂[1] (∂[1] θ)) z - z 0 * (∂[1] (∂[1] (∂[0] θ))) z +
    z 1 * (∂[1] (∂[1] (∂[1] θ))) z with hA3
  have bA2 : ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |A2 y| ≤ 14 * C * ‖y‖ ^ (1 : ℝ) * y 0 := temperatureBrackets_A2 hP hC hf
  have bA3 : ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      |A3 y| ≤ 14 * C * ‖y‖ ^ (1 : ℝ) * y 0 := temperatureBrackets_A3 hP hC hf
  refine ⟨2 ^ |(5 / 2 : ℝ) - 1 / 2| * (12 * C) + 2 ^ |(5 / 2 : ℝ) - 1 / 2| * (28 * C) +
    2 ^ |(3 / 2 : ℝ) - 1 / 2| * (2 * C), by positivity, ?_, ?_, ?_⟩
  · -- the `η` bracket
    refine (IsNearBound.of_axis_of_partialDeriv (K := 12 * C) (by positivity) (by norm_num)
      (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 _ ↦ ?_)).mono (by
        have : 0 ≤ 2 ^ |(5 / 2 : ℝ) - 1 / 2| * (28 * C) := by positivity
        have : 0 ≤ 2 ^ |(3 / 2 : ℝ) - 1 / 2| * (2 * C) := by positivity
        linarith)
    · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
      have c0 := differentiableAt_apply_coord 0 z
      have c1 := differentiableAt_apply_coord 1 z
      fun_prop
    · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
      have c0 := differentiableAt_apply_coord 0 z
      have c1 := differentiableAt_apply_coord 1 z
      obtain ⟨-, -, -, -, -, hθax, -⟩ := hf z b0 b1 b2
      obtain ⟨-, l001, -⟩ := hlim z b0 b1 b2
      have e0 : (∂[0] fun y ↦ (∂[0] θ) y - y 0 * (∂[0] (∂[0] θ)) y + y 1 * (∂[0] (∂[1] θ)) y -
          y 0 * (y 1 * L)) z =
          -(z 0 * (∂[0] (∂[0] (∂[0] θ))) z) + z 1 * ((∂[0] (∂[0] (∂[1] θ))) z - L) := by
        simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
          partialDeriv_coord, partialDeriv_const]
        simp
        ring
      have e1 : (∂[1] fun y ↦ (∂[0] θ) y - y 0 * (∂[0] (∂[0] θ)) y + y 1 * (∂[0] (∂[1] θ)) y -
          y 0 * (y 1 * L)) z = A1 z := by
        rw [hA1]
        simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
          partialDeriv_coord, partialDeriv_const]
        simp
        ring
      have t000 : |(∂[0] (∂[0] (∂[0] θ))) z| ≤ C * z 0 := hθax [0, 0, 0] (by simp) (by decide)
      have hz0 := apply_le_norm_of_nonneg (j := 0) b0
      have hz1 := apply_le_norm_of_nonneg (j := 1) b1.le
      have hA := bA1 z b0 b1 b2
      rw [Real.rpow_one] at hA
      rw [e0, e1, show (5 / 2 : ℝ) - 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have q0 : |-(z 0 * (∂[0] (∂[0] (∂[0] θ))) z) + z 1 * ((∂[0] (∂[0] (∂[1] θ))) z - L)| ≤
          2 * C * ‖z‖ ^ 2 := by
        have r1 : |z 0 * (∂[0] (∂[0] (∂[0] θ))) z| ≤ C * ‖z‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg b0]
          have := mul_le_mul hz0 t000 (abs_nonneg _) (norm_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left hz0 hC]
        have r2 : |z 1 * ((∂[0] (∂[0] (∂[1] θ))) z - L)| ≤ C * ‖z‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg b1.le]
          have := mul_le_mul hz1 l001 (abs_nonneg _) (norm_nonneg _)
          nlinarith
        calc _ ≤ |-(z 0 * (∂[0] (∂[0] (∂[0] θ))) z)| +
              |z 1 * ((∂[0] (∂[0] (∂[1] θ))) z - L)| := abs_add_le _ _
          _ ≤ C * ‖z‖ ^ 2 + C * ‖z‖ ^ 2 := by rw [abs_neg]; exact add_le_add r1 r2
          _ = 2 * C * ‖z‖ ^ 2 := by ring
      have q1 : |A1 z| ≤ 10 * C * ‖z‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hz0 (by positivity : (0 : ℝ) ≤ 10 * C * ‖z‖)
        nlinarith
      linarith
    · have h0 : (∂[0] θ) z = 0 := (hP.iteratedPartialDeriv_axis [0] (by simp) b0 b1).2 (by decide)
      have h01 : (∂[0] (∂[1] θ)) z = 0 :=
        (hP.iteratedPartialDeriv_axis [0, 1] (by simp) b0 b1).2 (by decide)
      simp only [h0, h01, b0]
      ring
  · -- the `ξ` bracket
    refine (IsNearBound.of_axis_of_partialDeriv (K := 28 * C) (by positivity) (by norm_num)
      (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 _ ↦ ?_)).mono (by
        have : 0 ≤ 2 ^ |(5 / 2 : ℝ) - 1 / 2| * (12 * C) := by positivity
        have : 0 ≤ 2 ^ |(3 / 2 : ℝ) - 1 / 2| * (2 * C) := by positivity
        linarith)
    · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
      have c0 := differentiableAt_apply_coord 0 z
      have c1 := differentiableAt_apply_coord 1 z
      fun_prop
    · obtain ⟨d0, d1, d00, d01, d10, d11, d100, d101, d010, d011, d110, d111⟩ := hpt z b0 b1 b2
      have c0 := differentiableAt_apply_coord 0 z
      have c1 := differentiableAt_apply_coord 1 z
      have e0 : (∂[0] fun y ↦ 3 * (∂[1] θ) y - y 0 * (∂[1] (∂[0] θ)) y +
          y 1 * (∂[1] (∂[1] θ)) y - y 0 * (y 0 * (L / 2))) z = A2 z := by
        rw [hA2]
        simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
          partialDeriv_coord, partialDeriv_const]
        simp
        ring
      have e1 : (∂[1] fun y ↦ 3 * (∂[1] θ) y - y 0 * (∂[1] (∂[0] θ)) y +
          y 1 * (∂[1] (∂[1] θ)) y - y 0 * (y 0 * (L / 2))) z = A3 z := by
        rw [hA3]
        simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
          partialDeriv_coord, partialDeriv_const]
        simp
        ring
      have hz0 := apply_le_norm_of_nonneg (j := 0) b0
      have hB2 := bA2 z b0 b1 b2
      have hB3 := bA3 z b0 b1 b2
      rw [Real.rpow_one] at hB2 hB3
      rw [e0, e1, show (5 / 2 : ℝ) - 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have := mul_le_mul_of_nonneg_left hz0 (by positivity : (0 : ℝ) ≤ 14 * C * ‖z‖)
      nlinarith
    · have h1 : (∂[1] θ) z = 0 := hP.iteratedPartialDeriv_temperature_axis 1 (by norm_num) b0 b1
      have h11 : (∂[1] (∂[1] θ)) z = 0 :=
        hP.iteratedPartialDeriv_temperature_axis 2 (by norm_num) b0 b1
      simp only [h1, h11, b0]
      ring
  · -- `∂ₓθ̄ - θ̄_xx(0) x₀`
    refine (IsNearBound.of_axis_of_partialDeriv (K := 2 * C) (by positivity) (by norm_num)
      (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 b2 ↦ ?_) (fun z b0 b1 _ ↦ ?_)).mono (by
        have : 0 ≤ 2 ^ |(5 / 2 : ℝ) - 1 / 2| * (12 * C) := by positivity
        have : 0 ≤ 2 ^ |(5 / 2 : ℝ) - 1 / 2| * (28 * C) := by positivity
        linarith)
    · obtain ⟨d0, -⟩ := hpt z b0 b1 b2
      have c0 := differentiableAt_apply_coord 0 z
      fun_prop
    · obtain ⟨d0, d1, d00, -⟩ := hpt z b0 b1 b2
      have c0 := differentiableAt_apply_coord 0 z
      obtain ⟨-, -, -, -, -, hθax, -⟩ := hf z b0 b1 b2
      have e0 : (∂[0] fun y ↦ (∂[0] θ) y - y 0 * xxDerivAtOrigin θ) z =
          (∂[0] (∂[0] θ)) z - xxDerivAtOrigin θ := by
        simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_mul,
          partialDeriv_coord, partialDeriv_const]
        simp
      have e1 : (∂[1] fun y ↦ (∂[0] θ) y - y 0 * xxDerivAtOrigin θ) z =
          (∂[1] (∂[0] θ)) z := by
        simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_mul,
          partialDeriv_coord, partialDeriv_const]
        simp
      have l00 := abs_sub_le_of_tendsto (g := ∂[0] (∂[0] θ))
        (fun w c0 c1 c2 ↦ ((hf w c0 c1 c2).2.2.2.1 [0, 0] (by simp)).1)
        (fun w c0 c1 c2 ↦ ((hf w c0 c1 c2).2.2.2.1 [0, 0] (by simp)).2)
        hP.tendsto_xxDeriv_temperature b0 b1 b2
      have t10 : |(∂[1] (∂[0] θ)) z| ≤ C * z 0 := hθax [1, 0] (by simp) (by decide)
      have hz0 := apply_le_norm_of_nonneg (j := 0) b0
      rw [e0, e1, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one]
      nlinarith [mul_le_mul_of_nonneg_left hz0 hC]
    · have h0 : (∂[0] θ) z = 0 := (hP.iteratedPartialDeriv_axis [0] (by simp) b0 b1).2 (by decide)
      simp only [h0, b0]
      ring

end TemperatureBrackets

end Euler.BoundaryBlowup
