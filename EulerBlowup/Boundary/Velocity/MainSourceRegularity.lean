/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.MainTerms
public import EulerBlowup.Boundary.LocalTheory.WallRegularity
import PDE.FDeriv.Laplacian.Regularity

/-!
# The main source is of class `C³` up to the wall

## Motivation

The estimates that bound functionals of the main source by derivatives of the source need the
main source to be differentiable up to the wall. How regular is the main source of a smooth
vorticity? (step 2 of the Euler outline, the main terms of the velocity; question `bb-steps`)

## The idea

The main source `Ω = Ω† χ₄ - Z` of Part I (6.40) is built from the vorticity `ω`, the stream `φ`
and the first derivatives of `φ† = φ r^{1/2}` on the support of the cutoff `χ₄`, the disc of
radius `2R₄ = 1/(128 C_l)`, and from the fixed profile `κ`. So if `ω` is of class `C³` within the
closed upper half-plane and `φ` is of class `C⁴` there inside the disc of radius `1/(2 C_l)`, then
`Ω` is of class `C³` within the closed upper half-plane. The partial derivatives of `φ†` are
total derivatives of a `C²` function; on the closed upper half-plane they are the derivatives
within it, which inherit the regularity of `φ`. By the regularity of the stream at the wall
(`IsRescaledStream.contDiffOn_higher`) this holds for every rescaled stream of a compactly
supported `C³` source.

## Main results

* `contDiffOn_mainSource`: the main source is `C³` within the closed upper half-plane for a
  vorticity of class `C³` there and a `C²` stream of class `C⁴` there inside the disc of radius
  `1/(2 C_l)` (all scales `C_l > 0`).
* `IsRescaledStream.contDiffOn_mainSource`: the same for every rescaled stream of a compactly
  supported `C³` source (all such sources and streams).
* `contDiffOn_closedUpper_of_eqOn`: a function that is `Cⁿ` within the closed upper half-plane
  inside a disc and agrees with a `Cⁿ` function outside a smaller disc is `Cⁿ` within the closed
  upper half-plane.

## Relations

The main source is defined in `MainTerms.lean`, and the regularity of the stream at the wall is
`IsRescaledStream.contDiffOn_higher` (`LocalTheory/WallRegularity.lean`).
`Stability/ScaleContinuity.lean` uses `IsRescaledStream.contDiffOn_mainSource`. No other module
uses the results of this module.

## What stays open

Nothing in this module.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.18), (6.34), (6.40).
-/

@[expose] public noncomputable section

open Set Metric
open PDE (laplacian)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {c : ℝ} {ω φ : ℝ^2 → ℝ}

/-- A function of class `Cⁿ` within the closed upper half-plane inside a disc of radius `r`
that agrees there outside a smaller disc with a `Cⁿ` function is of class `Cⁿ` within the closed
upper half-plane. -/
theorem contDiffOn_closedUpper_of_eqOn {n : WithTop ℕ∞} {f g : ℝ^2 → ℝ} {r ρ : ℝ}
    (hρr : ρ < r) (hf : ContDiffOn ℝ n f (H̄ ∩ ball 0 r)) (hg : ContDiff ℝ n g)
    (heq : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → f x = g x) : ContDiffOn ℝ n f H̄ := by
  refine contDiffOn_of_locally_contDiffOn fun x _ ↦ ?_
  by_cases hxr : ‖x‖ < r
  · exact ⟨ball 0 r, isOpen_ball, mem_ball_zero_iff.2 hxr, hf⟩
  · refine ⟨{y | ρ < ‖y‖}, isOpen_lt continuous_const continuous_norm, ?_, ?_⟩
    · change ρ < ‖x‖
      linarith [not_lt.1 hxr]
    · exact hg.contDiffOn.congr fun y hy ↦ heq y hy.1 hy.2

/-- The radius `r = 1 - C_l y` is smooth. -/
private theorem contDiff_radius (c : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (radius c) :=
  contDiff_const.sub (contDiff_const.mul
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)

/-- The disc of radius `2R₄` lies inside the disc of radius `1/(2 C_l)`. -/
private theorem two_mul_cutoffRadius_four_lt (hc : 0 < c) :
    2 * cutoffRadius c 4 < 1 / (2 * c) := by
  unfold cutoffRadius
  rw [show (2 : ℝ) * (4 ^ 4 * c)⁻¹ = 1 / (2 * c) * (1 / 64) by field_simp; norm_num]
  have : 0 < 1 / (2 * c) := by positivity
  linarith

/-- The disc of radius `1/(2 C_l)` lies inside the disc of radius `1/C_l`. -/
private theorem closedUpper_inter_ball_subset (hc : 0 < c) :
    H̄ ∩ ball (0 : ℝ^2) (1 / (2 * c)) ⊆ ball 0 (1 / c) := fun x hx ↦ by
  have h := hx.2
  rw [mem_ball_zero_iff] at h ⊢
  have : 1 / (2 * c) < 1 / c := by
    rw [div_lt_div_iff₀ (by positivity) hc]
    linarith
  linarith

/-- The localized weight `χ₄ r^{3/2}` is smooth. -/
private theorem contDiff_localCutoff_mul_weight (hc : 0 < c) {k : ℕ} :
    ContDiff ℝ k (fun x ↦ localCutoff c 4 x * (radius c x * integratingFactor c x)) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball (isOpen_compl_closedBall_cutoff c 4)
    (ball_union_compl_closedBall hc (by norm_num)) ?_ ?_
  · exact (contDiff_localCutoff c 4 k).contDiffOn.mul
      ((contDiff_radius c).contDiffOn.mul (contDiffOn_integratingFactor hc))
  · intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    simp [localCutoff_eq_zero hc hx.le]

/-- **The main source is `C³` up to the wall**: for `C_l > 0`, a vorticity of class `C³` within
the closed upper half-plane and a `C²` stream of class `C⁴` there inside the disc of radius
`1/(2 C_l)`, the main source of (6.40) is of class `C³` within the closed upper half-plane. -/
theorem contDiffOn_mainSource (hc : 0 < c) (hω : ContDiffOn ℝ 3 ω H̄) (hφ : ContDiff ℝ 2 φ)
    (hφ4 : ContDiffOn ℝ 4 φ (H̄ ∩ ball 0 (1 / (2 * c)))) :
    ContDiffOn ℝ 3 (mainSource c ω φ) H̄ := by
  set U := H̄ ∩ ball (0 : ℝ^2) (1 / (2 * c)) with hUdef
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_closedUpper_inter_ball (by positivity)
  have hUsub := closedUpper_inter_ball_subset hc
  have hlt := two_mul_cutoffRadius_four_lt hc
  have hw : ContDiffOn ℝ 4 (weightedStream c φ) U :=
    hφ4.mul ((contDiffOn_integratingFactor hc).mono hUsub)
  have hdw : ∀ j : Fin 2, ContDiffOn ℝ 3 (∂[j] (weightedStream c φ)) U := by
    intro j
    have h1 : ContDiffOn ℝ 3 (fun y ↦ fderivWithin ℝ (weightedStream c φ) U y) U :=
      hw.fderivWithin hU (by norm_num)
    have h2 : ContDiffOn ℝ 3
        (fun y ↦ fderivWithin ℝ (weightedStream c φ) U y (EuclideanSpace.single j 1)) U :=
      h1.clm_apply contDiffOn_const
    refine h2.congr fun y hy ↦ ?_
    have hIF : DifferentiableAt ℝ (integratingFactor c) y :=
      ((contDiffOn_integratingFactor hc (k := 1)).differentiableOn one_ne_zero y
        (hUsub hy)).differentiableAt (isOpen_ball.mem_nhds (hUsub hy))
    have hd : DifferentiableAt ℝ (weightedStream c φ) y :=
      ((hφ.differentiable (by norm_num)) y).mul hIF
    change fderiv ℝ (weightedStream c φ) y (EuclideanSpace.single j 1) = _
    rw [hd.fderivWithin (hU y hy)]
  have hχ : ContDiff ℝ 5 (localCutoff c 4) := contDiff_localCutoff c 4 5
  have hZ1 : ContDiffOn ℝ 3 (commutatorSource c 4 φ) H̄ := by
    refine contDiffOn_closedUpper_of_eqOn hlt ?_ (contDiff_const (c := (0 : ℝ))) ?_
    · unfold commutatorSource
      refine (contDiffOn_const.mul (ContDiffOn.sum fun j _ ↦ (hdw j).mul
        (hχ.partialDeriv j (by norm_num)).contDiffOn)).add ((hw.of_le (by norm_num)).mul ?_)
      exact (hχ.coordinate_laplacian (k := 3) (by norm_num)).contDiffOn
    · intro x _ hx
      exact commutatorSource_eq_zero hc φ (Or.inr hx)
  have hZ2 : ContDiffOn ℝ 3 (potentialSource c 4 φ) H̄ := by
    refine contDiffOn_closedUpper_of_eqOn hlt ?_ (contDiff_const (c := (0 : ℝ))) ?_
    · have hr := (contDiffOn_inv_radius_sq (c := c) hc (k := 3)).mono hUsub
      refine ContDiffOn.congr (f := fun x ↦ 3 / 4 * (c ^ 2 / radius c x ^ 2) *
        weightedStream c φ x * localCutoff c 4 x) ?_ fun x _ ↦ by unfold potentialSource; ring
      exact ((contDiffOn_const.mul hr).mul (hw.of_le (by norm_num))).mul
        (hχ.of_le (by norm_num)).contDiffOn
    · intro x _ hx
      exact potentialSource_eq_zero hc φ hx.le
  have hκ : ContDiff ℝ 3 (laplacian correctionProfile) :=
    (contDiff_correctionProfile 5).coordinate_laplacian (by norm_num)
  have hloc : ContDiffOn ℝ 3 (fun x ↦ localCutoff c 4 x * weightedVorticity c ω x) H̄ :=
    ((contDiff_localCutoff_mul_weight hc (k := 3)).contDiffOn.mul hω).congr fun x _ ↦ by
      simp only [weightedVorticity]
      ring
  unfold mainSource correctedSource
  exact hloc.sub ((hZ1.add hZ2).sub (contDiffOn_const.mul hκ.neg.contDiffOn))

/-- **The main source of a rescaled stream is `C³` up to the wall**: for `C_l > 0` and a
compactly supported `C³` source `ω`, the main source of `ω` with any of its rescaled streams at
the scale `C_l` is of class `C³` within the closed upper half-plane. -/
theorem IsRescaledStream.contDiffOn_mainSource (hc : 0 < c) (hφ : IsRescaledStream c ω φ)
    (hω : ContDiff ℝ 3 ω) (hωs : HasCompactSupport ω) :
    ContDiffOn ℝ 3 (mainSource c ω φ) H̄ :=
  Euler.BoundaryBlowup.contDiffOn_mainSource hc hω.contDiffOn hφ.contDiff
    (hφ.contDiffOn_higher hc hω hωs).2

end Euler.BoundaryBlowup
