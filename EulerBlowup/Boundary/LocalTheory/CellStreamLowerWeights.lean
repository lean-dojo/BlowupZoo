/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityWeights

/-!
# Even cutoffs and smooth weights for the localization of the cell stream

## Motivation

Which cutoffs and which powers of the radius does the localization of the cell stream use, and
why are they smooth and compatible with the symmetry in `x`? (step 1 of the Euler outline, the
local theory near the wall; question `bb-euler`)

## The idea

The construction of cell stream functions for vorticities of low regularity
(`isRescaledStream_add_vorticityCorrection`) multiplies a half-plane Green potential by a cutoff
and by powers of the radius `r = 1 - y`. The cutoffs are even in `x`, so that the reflection
class is kept, and the weights are

```text
χ r^{-1/2},     χ r^{-3/2},     (3/4) χ r^{-7/2}.
```

They are smooth on the plane because the cutoff vanishes before the axis `r = 0`, where the
powers of `r` are singular, and they are even in `x` because `r` does not depend on `x`. An even
cutoff is the average of a cutoff and its reflection in `x`.

## Main results

* `IsEvenWallCutoff`: a cutoff of the local theory that is even in `x` (definition).
* `exists_isEvenWallCutoff`: an even cutoff exists for **all** radii `0 < a < b < 1` (a
  construction).
* `cutoffInvFactor`, `cutoffInvRadiusFactor`, `cutoffPotentialFactor`: the three weights
  (definitions).
* `contDiff_cutoffInvFactor`, `contDiff_cutoffInvRadiusFactor`, `contDiff_cutoffPotentialFactor`:
  the weights are smooth on the plane, for **all** cutoffs of the local theory. They are cases of
  `contDiff_cutoff_mul`: a cutoff times a function that is smooth on the unit disc is smooth.
* `cutoffInvFactor_reflect`, `cutoffInvRadiusFactor_reflect`, `cutoffPotentialFactor_reflect`,
  `wallVorticityWeight_reflect`: the three weights and the vorticity weight `χ r^{3/2}` are even
  in `x`, for **all** even cutoffs.

## Relations

`IsEvenWallCutoff` extends `IsWallCutoff`, and the existence starts from `exists_isWallCutoff`
(both in `NearWallVelocityRepresentation.lean`). The radius `radius` is defined in
`RescaledSystem.lean`, the factor `integratingFactor` (`r^{1/2}`) in `IntegratingFactor.lean`,
and the weight `wallVorticityWeight` in `NearWallVelocityWeights.lean`; the symmetry and the
smoothness of the radius and of the factor are lemmas of `Localized/Setting.lean`.

`CellStreamLower.lean` uses the cutoffs and the three weights for the localized stream and its
correction. `CellStreamLowerHolder.lean` uses `exists_isEvenWallCutoff` and
`wallVorticityWeight_reflect` for the source of the Green potential.

## What stays open

Nothing in this module.
-/

@[expose] public noncomputable section

open Set Filter Metric PDE.Common
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- A cutoff of the local theory that is even in `x`. -/
structure IsEvenWallCutoff (χ : ℝ^2 → ℝ) (a b : ℝ) : Prop extends IsWallCutoff χ a b where
  /-- Evenness in `x`. -/
  even : ∀ x : ℝ^2, χ (coordinateReflection (0 : Fin 2) x) = χ x

/-- Even cutoffs of the local theory exist for all radii `0 < a < b < 1`. They keep the oddness
in `x` of the functions that the localization multiplies. Proof: the average of a cutoff and its
reflection in `x`. -/
theorem exists_isEvenWallCutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ χ : ℝ^2 → ℝ, IsEvenWallCutoff χ a b := by
  obtain ⟨χ₀, h⟩ := exists_isWallCutoff ha hab hb
  have hn (x : ℝ^2) : ‖coordinateReflection (0 : Fin 2) x‖ = ‖x‖ := norm_coordinateReflection _ x
  refine ⟨fun x ↦ (χ₀ x + χ₀ (coordinateReflection (0 : Fin 2) x)) / 2,
    ⟨⟨?_, ha, hab, hb, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩⟩
  · exact (h.contDiff.add (h.contDiff.comp (contDiff_coordinateReflection (0 : Fin 2) ⊤))).div_const
      2
  · rw [h.eq_one x hx, h.eq_one _ ((hn x).le.trans hx)]
    norm_num
  · rw [h.eq_zero x hx, h.eq_zero _ (hx.trans (hn x).ge)]
    norm_num
  · obtain ⟨h1, h2⟩ := h.mem_Icc x
    obtain ⟨h3, h4⟩ := h.mem_Icc (coordinateReflection (0 : Fin 2) x)
    exact ⟨by linarith, by linarith⟩
  · rw [coordinateReflection_involutive]
    ring

/-- The plane is the union of the unit disc and the outside of a smaller closed disc. -/
private theorem ball_one_union {b : ℝ} (hb : b < 1) :
    ball (0 : ℝ^2) 1 ∪ (closedBall (0 : ℝ^2) b)ᶜ = univ := by
  have h := ball_one_union_compl_closedBall (b := b) hb
  rwa [div_one] at h

/-- A cutoff times a function smooth on the unit disc is smooth. -/
theorem contDiff_cutoff_mul {χ g : ℝ^2 → ℝ} {a b : ℝ} (hχ : IsWallCutoff χ a b)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (ball (0 : ℝ^2) 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ χ x * g x) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball isClosed_closedBall.isOpen_compl
    (ball_one_union hχ.lt_one) (hχ.contDiff.contDiffOn.mul hg) ?_
  intro x hx
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
  simp [hχ.eq_zero x hx.le]

private theorem radius_one_pos_of_mem_ball {x : ℝ^2} (hx : x ∈ ball (0 : ℝ^2) 1) :
    0 < radius 1 x :=
  radius_pos_of_norm_lt one_pos (by simpa using hx)

private theorem contDiffOn_radius {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (radius 1) (ball (0 : ℝ^2) 1) := by
  unfold radius
  exact (contDiff_const.sub (contDiff_const.mul
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)).contDiffOn

private theorem contDiffOn_factor {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (integratingFactor 1) (ball (0 : ℝ^2) 1) := by
  have h := contDiffOn_integratingFactor (c := 1) one_pos (k := k)
  rwa [div_one] at h

private theorem integratingFactor_pos_of_mem_ball {x : ℝ^2} (hx : x ∈ ball (0 : ℝ^2) 1) :
    0 < integratingFactor 1 x :=
  Real.sqrt_pos.2 (radius_one_pos_of_mem_ball hx)

/-- The weight `χ r^{-1/2}`. -/
def cutoffInvFactor (χ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  χ x * (integratingFactor 1 x)⁻¹

/-- The weight `χ r^{-3/2}`. -/
def cutoffInvRadiusFactor (χ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  χ x * (radius 1 x * integratingFactor 1 x)⁻¹

/-- The weight `(3/4) χ r^{-7/2}`. -/
def cutoffPotentialFactor (χ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  χ x * (3 / 4 * (radius 1 x ^ 3 * integratingFactor 1 x)⁻¹)

variable {χ : ℝ^2 → ℝ} {a b : ℝ}

/-- The weight `χ r^{-1/2}` is smooth. -/
theorem contDiff_cutoffInvFactor (hχ : IsWallCutoff χ a b) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffInvFactor χ) :=
  contDiff_cutoff_mul hχ (contDiffOn_factor.inv fun _ hx ↦
    (integratingFactor_pos_of_mem_ball hx).ne')

/-- The weight `χ r^{-3/2}` is smooth. -/
theorem contDiff_cutoffInvRadiusFactor (hχ : IsWallCutoff χ a b) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffInvRadiusFactor χ) :=
  contDiff_cutoff_mul hχ ((contDiffOn_radius.mul contDiffOn_factor).inv fun _ hx ↦
    (mul_pos (radius_one_pos_of_mem_ball hx) (integratingFactor_pos_of_mem_ball hx)).ne')

/-- The weight `(3/4) χ r^{-7/2}` is smooth. -/
theorem contDiff_cutoffPotentialFactor (hχ : IsWallCutoff χ a b) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffPotentialFactor χ) :=
  contDiff_cutoff_mul hχ (contDiffOn_const.mul (((contDiffOn_radius.pow 3).mul
    contDiffOn_factor).inv fun _ hx ↦ (mul_pos (pow_pos (radius_one_pos_of_mem_ball hx) 3)
      (integratingFactor_pos_of_mem_ball hx)).ne'))

/-- The weights are even in `x` for an even cutoff. -/
theorem cutoffInvFactor_reflect (hχ : IsEvenWallCutoff χ a b) (x : ℝ^2) :
    cutoffInvFactor χ (coordinateReflection (0 : Fin 2) x) = cutoffInvFactor χ x := by
  simp [cutoffInvFactor, hχ.even, integratingFactor_coordinateReflection_zero]

/-- The weights are even in `x` for an even cutoff. -/
theorem cutoffInvRadiusFactor_reflect (hχ : IsEvenWallCutoff χ a b) (x : ℝ^2) :
    cutoffInvRadiusFactor χ (coordinateReflection (0 : Fin 2) x) = cutoffInvRadiusFactor χ x := by
  simp [cutoffInvRadiusFactor, hχ.even, integratingFactor_coordinateReflection_zero,
    radius_coordinateReflection]

/-- The weights are even in `x` for an even cutoff. -/
theorem cutoffPotentialFactor_reflect (hχ : IsEvenWallCutoff χ a b) (x : ℝ^2) :
    cutoffPotentialFactor χ (coordinateReflection (0 : Fin 2) x) = cutoffPotentialFactor χ x := by
  simp [cutoffPotentialFactor, hχ.even, integratingFactor_coordinateReflection_zero,
    radius_coordinateReflection]

/-- The vorticity weight `χ r^{3/2}` is even in `x` for an even cutoff. -/
theorem wallVorticityWeight_reflect (hχ : IsEvenWallCutoff χ a b) (x : ℝ^2) :
    wallVorticityWeight χ (coordinateReflection (0 : Fin 2) x) = wallVorticityWeight χ x := by
  simp [wallVorticityWeight, hχ.even, integratingFactor_coordinateReflection_zero,
    radius_coordinateReflection]

end Euler.BoundaryBlowup
