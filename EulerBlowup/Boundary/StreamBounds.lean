/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import PDE.Fluid.Euler.Axisymmetric.CylinderStreamBound
import PDE.FDeriv.PartialDeriv.Transforms

/-!
# Bounds for the stream function away from the support (Part I, Lemma 6.4)

## Motivation

The elliptic equation of the cylinder has no explicit kernel, and the comparison with the
half-plane is local. How large is the rescaled stream function at a point of the cell far from
the support of the vorticity? (step 2 of the Euler outline, the elliptic estimates; question
`bb-euler`)

## The idea

Chen and Hou, Part I, Lemma 6.1 (imported there from their earlier work): if the angular
vorticity `ω^θ` is odd in `z`, `2`-periodic and supported in the half-disk
`(r - 1)² + z² < 1/4` of the first period `D₁ = {0 ≤ r ≤ 1, |z| ≤ 1}`, then for `1/4 < r ≤ 1`,
`|z| ≤ 1`,

```text
|φ̃(r, z)| ≤ C ∫_{D₁} |ω^θ(r₁, z₁)| (1 + |log((r - r₁)² + (z - z₁)²)|) r₁ dr₁ dz₁.
```

The bound is `Euler.Cylinder.abs_le_two_mul_integral_logKernel` of PDEAtlas, with `C = 2`, for a
solution of the stream function equation on a meridian rectangle that vanishes on the boundary
of the rectangle. It is a comparison with the Newtonian potential. Only continuity of `ω^θ` is
used; the Hölder regularity of the paper is needed for existence, not for the bound.

Lemma 6.4, proved in this module, is the rescaled form: for a rescaled stream function at the
scale `C_l` (Part I (6.13), `IsRescaledStream`) whose vorticity vanishes outside the disk of
radius `S` with `C_l S < 1/4`, and `|ω(x)| (1 + |x|^β) ≤ A` on the cell, at points `x` of the
cell with `|x| > 2S` and `r = 1 - C_l y > 1/4`,

```text
|φ(x)| ≤ 12π A (1 + |log(C_l |x|)|) S^{2-β},
```

uniformly in `β ∈ [0, 1)`. Undoing the rescaling turns the rescaled problem into the physical
problem on `D₁` with the vorticity `r ω(z/C_l, (1-r)/C_l)` (`streamOperator_unscaled`). The
horizontal sides of `D₁` carry zero values by oddness and periodicity, the wall and the axis by
the boundary conditions (`IsRescaledStream.eq_zero_on_boundary`). On the support
`|x - x₁| ≍ |x|`, so the logarithm is `log(C_l |x|)` up to `log 2`, and the weighted area of the
disk of radius `S` is at most `2π S^{2-β}`. The support size `S` need not be at least one.

## Main results

* `rescaledPoint`, `closedRescaledCell`: the map `(r, z) ↦ (z / C_l, (1 - r) / C_l)`, the
  inverse of the change of variables (6.9), and the closed cell
  `{|x| ≤ C_l⁻¹, 0 ≤ y ≤ C_l⁻¹}` (definitions).
* `radius_rescaledPoint`, `norm_rescaledPoint`, `contDiff_rescaledPoint`,
  `rescaledPoint_mem_rescaledDomain`, `rescaledPoint_mem_closedRescaledCell`: the radius of the
  rescaled point is `r`, its norm is the distance to the wall point `(1, 0)` over `C_l`, the map
  is smooth, and it maps the open rectangle into the rescaled domain and `D₁` into the closed
  cell (**all** scales `C_l > 0`; the first for `C_l ≠ 0`).
* `streamOperator_unscaled`: the stream operator of the cylinder, applied to
  `C_l² φ(z / C_l, (1 - r) / C_l)`, is the rescaled operator
  `-Δφ + (C_l / r) φ_y + (C_l² / r²) φ` of (6.13) at the rescaled point (**all** `C_l ≠ 0`,
  points with `r ≠ 0` and `φ` of class `C²` at the rescaled point).
* `IsRescaledStream.eq_zero_on_boundary`: a rescaled stream function vanishes at the rescaled
  points of the boundary of `D₁` (**all** rescaled stream functions at a scale `C_l > 0`).
* `abs_rescaledStream_le`: Part I, Lemma 6.4, for **all** scales `C_l > 0`, rescaled stream
  functions of a vorticity that is continuous on the closed cell, `S > 0` with `C_l S < 1/4`,
  `β < 1` and `A`.

## Relations

`IsRescaledStream`, `radius` and `rescaledDomain` are from `Interfaces/Statements.lean`.
PDEAtlas has the stream operator of the cylinder (`Euler.Cylinder.streamOperator`), the bound of
Lemma 6.1 and the integral of the weight `(1 + |v|^β)⁻¹` over a disk
(`Euler.Cylinder.integral_closedBall_inv_one_add_rpow_le`).

`abs_weightedStream_le_far` (`Localized/Setting.lean`) is the weighted form of Lemma 6.4,
proved from `abs_rescaledStream_le`. `streamOperator_unscaled` and
`IsRescaledStream.eq_zero_on_boundary` give the sup bound `IsRescaledStream.abs_le`
(`LocalTheory/NearWallVelocityBound.lean`) and, in `StreamExistence.lean`, the uniqueness
`IsRescaledStream.eqOn` and the passage `isRescaledStream_of_isStreamFunction` from the cylinder
to the cell. `rescaledPoint` is used in `LocalTheory/CellStream.lean`, and `rescaledPoint` and
`closedRescaledCell` in the lift of the solution to the cylinder (`Blowup/LiftSolution.lean`).

## What stays open

Existence of a rescaled stream function is not proved in this module. The bound of Lemma 6.4
is for points with `|x| > 2S` and `r > 1/4`; near the support the stream function is estimated
in the folder `Localized`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemmas 6.1 and 6.4 and
  Appendix C.3.1.
* J. Chen and T. Y. Hou, *Finite time blowup of 2D Boussinesq and 3D Euler equations with
  C^{1,α} velocity and boundary*, Comm. Math. Phys. 383 (2021), for Lemma 6.1.
-/

@[expose] public section

open PDE (laplacian partialDeriv)

namespace Euler.BoundaryBlowup

open EuclideanSpace MeasureTheory Euler.Cylinder
open scoped Real

set_option linter.missingDocs true

noncomputable section

/-! ### Undoing the rescaling -/

/-- The rescaled point `(z / C_l, (1 - r) / C_l)` of the meridian point `(r, z)` at the scale
`C_l`: the inverse of `(x, y) ↦ (r, z) = (1 - C_l y, C_l x)` of (6.9). -/
def rescaledPoint (scale : ℝ) (p : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![p 1 / scale, (1 - p 0) / scale]

/-- The first coordinate of the rescaled point is `z / C_l`. -/
@[simp]
theorem rescaledPoint_apply_zero (scale : ℝ) (p : ℝ^2) :
    rescaledPoint scale p 0 = p 1 / scale := by
  simp [rescaledPoint]

/-- The second coordinate of the rescaled point is `(1 - r) / C_l`. -/
@[simp]
theorem rescaledPoint_apply_one (scale : ℝ) (p : ℝ^2) :
    rescaledPoint scale p 1 = (1 - p 0) / scale := by
  simp [rescaledPoint]

/-- The radius of the rescaled point is the meridian radius. -/
theorem radius_rescaledPoint {scale : ℝ} (hc : scale ≠ 0) (p : ℝ^2) :
    radius scale (rescaledPoint scale p) = p 0 := by
  simp only [radius, rescaledPoint_apply_one]
  field_simp
  ring

/-- The linear part `(r, z) ↦ (z / C_l, -r / C_l)` of `rescaledPoint`. -/
def rescaledLinear (scale : ℝ) : ℝ^2 →L[ℝ] ℝ^2 :=
  scale⁻¹ • ((proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).smulRight (single (0 : Fin 2) (1 : ℝ)) -
    (proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).smulRight (single (1 : Fin 2) (1 : ℝ)))

/-- `rescaledPoint` is affine. -/
theorem rescaledPoint_eq (scale : ℝ) (p : ℝ^2) :
    rescaledPoint scale p = rescaledLinear scale p + WithLp.toLp 2 ![0, 1 / scale] := by
  ext i
  fin_cases i <;> simp [rescaledPoint, rescaledLinear] <;> ring

/-- **The rescaled operator is the physical stream operator.** For `C_l ≠ 0` the physical
stream function `φ̃(r, z) = C_l² φ(z / C_l, (1 - r) / C_l)` satisfies
`streamOperator φ̃ = -Δφ + (C_l / r) φ_y + (C_l² / r²) φ` at the rescaled point, the operator
of Part I (6.13) with `r = 1 - C_l y`. It carries a problem of the cell to the cylinder, where
the bounds of the stream operator are known. Proof: the chain rule for the affine map
`rescaledPoint`, which exchanges the two coordinates and divides by `C_l`. -/
theorem streamOperator_unscaled {scale : ℝ} (hc : scale ≠ 0) {φ : ℝ^2 → ℝ} {p : ℝ^2}
    (hp : p 0 ≠ 0) (hφ : ContDiffAt ℝ 2 φ (rescaledPoint scale p)) :
    streamOperator (fun q ↦ scale ^ 2 * φ (rescaledPoint scale q)) p =
      -laplacian φ (rescaledPoint scale p) +
        scale / radius scale (rescaledPoint scale p) *
          (∂[(1 : Fin 2)] φ) (rescaledPoint scale p) +
        scale ^ 2 / radius scale (rescaledPoint scale p) ^ 2 *
          φ (rescaledPoint scale p) := by
  set b : ℝ^2 := WithLp.toLp 2 ![0, 1 / scale]
  set A := rescaledLinear scale
  set φ' : ℝ^2 → ℝ := fun y ↦ φ (y + b)
  have hfun : (fun q ↦ scale ^ 2 * φ (rescaledPoint scale q)) =
      fun q ↦ scale ^ 2 * (φ' ∘ A) q := by
    funext q
    simp [φ', A, b, rescaledPoint_eq]
  have hAp : A p + b = rescaledPoint scale p := (rescaledPoint_eq scale p).symm
  have hφ' : ContDiffAt ℝ 2 φ' (A p) := by
    have : ContDiffAt ℝ 2 (fun y : ℝ^2 ↦ y + b) (A p) := (contDiff_id.add contDiff_const).contDiffAt
    exact (hAp ▸ hφ).comp (A p) this
  have hA0 : A (single (0 : Fin 2) 1) = (-scale⁻¹) • single (1 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp [A, rescaledLinear]
  have hA1 : A (single (1 : Fin 2) 1) = scale⁻¹ • single (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp [A, rescaledLinear]
  have htr1 : ∀ j : Fin 2, (∂[j] φ') = fun y ↦ (∂[j] φ) (y + b) :=
    fun j ↦ PDE.partialDeriv_comp_add_right j φ b
  have htr2 : ∀ j : Fin 2, (∂[j] (∂[j] φ')) = fun y ↦ (∂[j] (∂[j] φ)) (y + b) := by
    intro j
    rw [htr1 j]
    exact PDE.partialDeriv_comp_add_right j (∂[j] φ) b
  have hdd0 := PDE.CoordinateSystems.secondPartialDeriv_comp_clm_of_eq A hA0 hφ'
  have hdd1 := PDE.CoordinateSystems.secondPartialDeriv_comp_clm_of_eq A hA1 hφ'
  have hd0 := PDE.CoordinateSystems.partialDeriv_comp_clm_of_eq A hA0
    (hφ'.differentiableAt (by norm_num))
  rw [htr2] at hdd0 hdd1
  rw [htr1] at hd0
  simp only at hdd0 hdd1 hd0
  rw [hAp] at hdd0 hdd1 hd0
  rw [hfun, streamOperator_const_mul, streamOperator, laplacian, Fin.sum_univ_two, hdd0, hdd1,
    hd0, laplacian, Fin.sum_univ_two, radius_rescaledPoint hc]
  simp only [Function.comp_apply, φ']
  rw [hAp]
  field_simp
  ring

/-! ### Lemma 6.4 -/

/-- The closed rescaled cell `{|x| ≤ C_l⁻¹, 0 ≤ y ≤ C_l⁻¹}`, the closure of the domain of
(6.12). -/
def closedRescaledCell (scale : ℝ) : Set (ℝ^2) :=
  {x | |x 0| ≤ 1 / scale ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / scale}

/-- The rescaled point maps the closed rectangle `D₁` into the closed rescaled cell. -/
theorem rescaledPoint_mem_closedRescaledCell {scale : ℝ} (hc : 0 < scale) {q : ℝ^2}
    (hq : q ∈ closedMeridianRectangle (-1) 1) :
    rescaledPoint scale q ∈ closedRescaledCell scale := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rescaledPoint_apply_zero, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨hq.2.2.1, hq.2.2.2⟩) hc.le
  · rw [rescaledPoint_apply_one]
    exact div_nonneg (by linarith [hq.2.1]) hc.le
  · rw [rescaledPoint_apply_one]
    exact div_le_div_of_nonneg_right (by linarith [hq.1]) hc.le

/-- The rescaled point maps the open rectangle into the rescaled domain of (6.12). -/
theorem rescaledPoint_mem_rescaledDomain {scale : ℝ} (hc : 0 < scale) {q : ℝ^2}
    (hq : q ∈ meridianRectangle (-1) 1) :
    rescaledPoint scale q ∈ rescaledDomain scale := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rescaledPoint_apply_zero, abs_div, abs_of_pos hc]
    exact div_lt_div_of_pos_right (abs_lt.2 ⟨hq.2.2.1, hq.2.2.2⟩) hc
  · rw [rescaledPoint_apply_one]
    exact div_pos (by linarith [hq.2.1]) hc
  · rw [rescaledPoint_apply_one]
    exact div_lt_div_of_pos_right (by linarith [hq.1]) hc

/-- The norm of the rescaled point is the distance to the wall point `(1, 0)` over `C_l`. -/
theorem norm_rescaledPoint {scale : ℝ} (hc : 0 < scale) (q : ℝ^2) :
    ‖rescaledPoint scale q‖ = ‖q - WithLp.toLp 2 ![1, 0]‖ / scale := by
  have h1 : ‖rescaledPoint scale q‖ ^ 2 = (‖q - WithLp.toLp 2 ![1, 0]‖ / scale) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, div_pow, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, rescaledPoint_apply_zero, rescaledPoint_apply_one,
      PiLp.sub_apply]
    simp
    field_simp
    ring
  have h2 : 0 ≤ ‖q - WithLp.toLp 2 ![1, 0]‖ / scale := div_nonneg (norm_nonneg _) hc.le
  exact (pow_left_inj₀ (norm_nonneg _) h2 two_ne_zero).1 h1

/-- The rescaled point is a smooth function of the meridian point. -/
theorem contDiff_rescaledPoint (scale : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rescaledPoint scale) := by
  have : rescaledPoint scale = fun p ↦ rescaledLinear scale p + WithLp.toLp 2 ![0, 1 / scale] :=
    funext (rescaledPoint_eq scale)
  rw [this]
  exact (rescaledLinear scale).contDiff.add contDiff_const

/-- A rescaled stream function vanishes on the vertical sides `x = ±C_l⁻¹` of the cell, by
oddness and periodicity. -/
theorem IsRescaledStream.eq_zero_of_abs_eq {scale : ℝ} (hc : 0 < scale) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream scale ω φ) {u : ℝ^2} (hu0 : |u 0| = 1 / scale) (hu1 : 0 ≤ u 1) :
    φ u = 0 := by
  have hrefl := hφ.odd u hu1
  rcases abs_eq (by positivity) |>.1 hu0 with h | h
  · have hshift : PDE.Common.coordinateReflection (0 : Fin 2) u +
        EuclideanSpace.single 0 (2 / scale) = u := by
      ext i
      fin_cases i
      · simp [PDE.Common.coordinateReflection_apply_same, h]
        ring
      · simp
    have hper := hφ.periodic (PDE.Common.coordinateReflection (0 : Fin 2) u)
    rw [hshift, hrefl] at hper
    linarith
  · have hshift : u + EuclideanSpace.single 0 (2 / scale) =
        PDE.Common.coordinateReflection (0 : Fin 2) u := by
      ext i
      fin_cases i
      · simp [PDE.Common.coordinateReflection_apply_same, h]
        ring
      · simp
    have hper := hφ.periodic u
    rw [hshift, hrefl] at hper
    linarith

/-- A rescaled stream function vanishes at the rescaled points of the boundary of the physical
rectangle `D₁`: the wall, the axis (boundary conditions) and the lines `z = ±1` (oddness and
periodicity). -/
theorem IsRescaledStream.eq_zero_on_boundary {scale : ℝ} (hc : 0 < scale) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream scale ω φ) {q : ℝ^2} (hq : q ∈ closedMeridianRectangle (-1) 1)
    (hqU : q ∉ meridianRectangle (-1) 1) : φ (rescaledPoint scale q) = 0 := by
  have hcases : q 0 = 0 ∨ q 0 = 1 ∨ q 1 = -1 ∨ q 1 = 1 := by
    by_contra h
    push Not at h
    exact hqU ⟨lt_of_le_of_ne hq.1 (Ne.symm h.1), lt_of_le_of_ne hq.2.1 h.2.1,
      lt_of_le_of_ne hq.2.2.1 (Ne.symm h.2.2.1), lt_of_le_of_ne hq.2.2.2 h.2.2.2⟩
  have hT1 : 0 ≤ rescaledPoint scale q 1 := by
    rw [rescaledPoint_apply_one]
    exact div_nonneg (by linarith [hq.2.1]) hc.le
  rcases hcases with h | h | h | h
  · exact hφ.boundary _ (Or.inr (by simp [h]))
  · exact hφ.boundary _ (Or.inl (by simp [h]))
  · exact hφ.eq_zero_of_abs_eq hc (by
      rw [rescaledPoint_apply_zero, h, abs_div, abs_neg, abs_one, abs_of_pos hc]) hT1
  · exact hφ.eq_zero_of_abs_eq hc (by
      rw [rescaledPoint_apply_zero, h, abs_div, abs_one, abs_of_pos hc]) hT1

/-- **Part I, Lemma 6.4.** Let `φ` be a rescaled stream function of `ω` at the scale `C_l > 0`
(`IsRescaledStream`), with `ω` continuous on the closed cell, vanishing on the cell outside the
disk of radius `S > 0`, `C_l S < 1/4`, and `|ω(x)| (1 + |x|^β) ≤ A` on the cell for some
`β < 1`. Then at every point `x` of the cell with `|x| > 2S` and `r = 1 - C_l y > 1/4`,
`|φ(x)| ≤ 12π A (1 + |log(C_l |x|)|) S^{2-β}`. It is the bound of the stream function at
points far from the support of the vorticity, which the localization of the elliptic equation
needs. Proof: undo the rescaling, apply the bound of Lemma 6.1 on the rectangle `D₁`, and bound
the integrand on the support, where the distance to `x` lies between `|x|/2` and `3|x|/2`. -/
theorem abs_rescaledStream_le {c : ℝ} (hc : 0 < c) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) (hω : ContinuousOn ω (closedRescaledCell c)) {S A β : ℝ}
    (hS : 0 < S) (hcS : c * S < 1 / 4) (hβ1 : β < 1)
    (hsupp : ∀ ⦃x : ℝ^2⦄, x ∈ closedRescaledCell c → S < ‖x‖ → ω x = 0)
    (hA : ∀ ⦃x : ℝ^2⦄, x ∈ closedRescaledCell c → |ω x| * (1 + ‖x‖ ^ β) ≤ A)
    {x : ℝ^2} (hx : x ∈ closedRescaledCell c) (hxS : 2 * S < ‖x‖)
    (hxr : 1 / 4 < 1 - c * x 1) :
    |φ x| ≤ 12 * π * A * (1 + |Real.log (c * ‖x‖)|) * S ^ (2 - β) := by
  set T := rescaledPoint c
  set φt : ℝ^2 → ℝ := fun q ↦ c ^ 2 * φ (T q)
  set ωt : ℝ^2 → ℝ := fun q ↦ q 0 * ω (T q)
  set P : ℝ^2 := WithLp.toLp 2 ![1 - c * x 1, c * x 0]
  have hTP : T P = x := by
    ext i
    fin_cases i <;> simp [T, P, rescaledPoint] <;> field_simp
  have hx0 := abs_le.1 hx.1
  have hP : P ∈ closedMeridianRectangle (-1) 1 := by
    have h1 : c * x 1 ≤ 1 := by
      have := hx.2.2
      rwa [le_div_iff₀ hc, mul_comm] at this
    have h2 : c * |x 0| ≤ 1 := by
      have := hx.1
      rwa [le_div_iff₀ hc, mul_comm] at this
    have h3 := abs_le.1 (show |c * x 0| ≤ 1 by rwa [abs_mul, abs_of_pos hc])
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P] <;> nlinarith [hx.2.1]
  have hP0 : 1 / 4 ≤ P 0 := by simp [P]; linarith
  have hφ2 : ContDiff ℝ 2 φ := hφ.contDiff
  have hT2 : ContDiff ℝ 2 T := (contDiff_rescaledPoint c).of_le (by norm_num)
  -- The physical problem on `D₁`.
  have key := abs_le_two_mul_integral_logKernel (a := -1) (b := 1) (ω := ωt) (φ := φt)
    ((contDiff_const.mul (hφ2.comp hT2)).continuous.continuousOn)
    (fun q _ ↦ (contDiff_const.mul (hφ2.comp hT2)).contDiffAt)
    (fun q hq ↦ by
      have hT := rescaledPoint_mem_rescaledDomain hc hq
      rw [streamOperator_unscaled hc.ne' hq.1.ne' hφ2.contDiffAt, hφ.equation _ hT,
        radius_rescaledPoint hc.ne'])
    (fun q hq hqU ↦ by
      simp only [φt]
      rw [hφ.eq_zero_on_boundary hc hq hqU, mul_zero])
    (((proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.continuousOn).mul
      (hω.comp hT2.continuous.continuousOn fun q hq ↦ rescaledPoint_mem_closedRescaledCell hc hq))
    (fun q hq hωq ↦ by
      have hωT : ω (T q) ≠ 0 := right_ne_zero_of_mul hωq
      have hnorm : ‖T q‖ ≤ S := by
        by_contra h
        exact hωT (hsupp (rescaledPoint_mem_closedRescaledCell hc hq) (not_le.1 h))
      have h1 : (1 - q 0) / c ≤ S := by
        have := (PiLp.norm_apply_le (T q) 1).trans hnorm
        simp only [T, rescaledPoint_apply_one, Real.norm_eq_abs] at this
        exact (le_abs_self _).trans this
      rw [div_le_iff₀ hc] at h1
      nlinarith)
    hP hP0
  -- The left side.
  have hlhs : |φt P| = c ^ 2 * |φ x| := by
    simp only [φt, hTP, abs_mul, abs_pow, abs_of_pos hc]
  rw [hlhs] at key
  -- Bounding the integrand.
  have hA0 : 0 ≤ A := by
    have := hA hx
    have hpos : 0 < 1 + ‖x‖ ^ β := by
      have := Real.rpow_nonneg (norm_nonneg x) β
      linarith
    nlinarith [abs_nonneg (ω x)]
  set Lx : ℝ := 1 + |Real.log (c * ‖x‖)|
  have hLx : 0 ≤ Lx := by positivity
  set w : ℝ^2 := WithLp.toLp 2 ![1, 0]
  set h : ℝ^2 → ℝ := fun q ↦ (1 + (‖q - w‖ / c) ^ β)⁻¹
  have hrp : ∀ q : ℝ^2, 0 ≤ (‖q - w‖ / c) ^ β := fun q ↦
    Real.rpow_nonneg (div_nonneg (norm_nonneg (q - w)) hc.le) β
  have hh0 : ∀ q, 0 ≤ h q := fun q ↦ inv_nonneg.2 (by linarith [hrp q])
  have hh1 : ∀ q, h q ≤ 1 := fun q ↦ inv_le_one_of_one_le₀ (by linarith [hrp q])
  set G : ℝ^2 → ℝ := fun q ↦ 3 * Lx * A * (Metric.closedBall w (c * S)).indicator h q
  have hG0 : ∀ q, 0 ≤ G q := fun q ↦
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun q _ ↦ hh0 q) q)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hG : ∀ q ∈ closedMeridianRectangle (-1) 1,
      |ωt q| * (1 + |Real.log ((P 0 - q 0) ^ 2 + (P 1 - q 1) ^ 2)|) * q 0 ≤ G q := by
    intro q hq
    by_cases hz : ω (T q) = 0
    · simp only [ωt, hz, mul_zero, abs_zero, zero_mul]
      exact hG0 q
    have hTq := rescaledPoint_mem_closedRescaledCell hc hq
    have hnorm : ‖T q‖ ≤ S := by
      by_contra h'
      exact hz (hsupp hTq (not_le.1 h'))
    have hTn : ‖T q‖ = ‖q - w‖ / c := norm_rescaledPoint hc q
    have hball : q ∈ Metric.closedBall w (c * S) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [hTn, div_le_iff₀ hc] at hnorm
      linarith
    have hGq : G q = 3 * Lx * A * (1 + ‖T q‖ ^ β)⁻¹ := by
      simp only [G, Set.indicator_of_mem hball, h, hTn]
    have hpos : 0 < 1 + ‖T q‖ ^ β := by
      linarith [Real.rpow_nonneg (norm_nonneg (T q)) β]
    have hωb : |ω (T q)| ≤ A * (1 + ‖T q‖ ^ β)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      exact hA hTq
    -- The logarithm.
    set u : ℝ := ‖x - T q‖
    have hu1 : ‖x‖ / 2 < u := by
      have := norm_sub_norm_le x (T q)
      linarith
    have hu2 : u < 3 * ‖x‖ / 2 := by
      have := norm_sub_le x (T q)
      linarith
    have hxpos : 0 < ‖x‖ := by linarith
    have hupos : 0 < u := by linarith
    have hd : (P 0 - q 0) ^ 2 + (P 1 - q 1) ^ 2 = (c * u) ^ 2 := by
      rw [mul_pow, show u = ‖x - T q‖ from rfl, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp only [P, T, PiLp.sub_apply, rescaledPoint_apply_zero, rescaledPoint_apply_one]
      simp
      field_simp
      ring
    have hlogu : |Real.log (u / ‖x‖)| ≤ Real.log 2 := by
      have hr1 : 1 / 2 < u / ‖x‖ := by rw [lt_div_iff₀ hxpos]; linarith
      have hr2 : u / ‖x‖ < 3 / 2 := by rw [div_lt_iff₀ hxpos]; linarith
      rw [abs_le]
      constructor
      · have : Real.log (1 / 2) ≤ Real.log (u / ‖x‖) :=
          Real.log_le_log (by norm_num) hr1.le
        rw [one_div, Real.log_inv] at this
        linarith
      · have : Real.log (u / ‖x‖) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
        exact this
    have hlogd : 1 + |Real.log ((P 0 - q 0) ^ 2 + (P 1 - q 1) ^ 2)| ≤ 3 * Lx := by
      rw [hd, Real.log_pow, show c * u = (c * ‖x‖) * (u / ‖x‖) by field_simp,
        Real.log_mul (by positivity) (by positivity)]
      have := abs_add_le (Real.log (c * ‖x‖)) (Real.log (u / ‖x‖))
      have h2 : |((2 : ℕ) : ℝ) * (Real.log (c * ‖x‖) + Real.log (u / ‖x‖))| =
          2 * |Real.log (c * ‖x‖) + Real.log (u / ‖x‖)| := by
        rw [abs_mul]
        norm_num
      rw [h2]
      simp only [Lx]
      nlinarith [abs_nonneg (Real.log (c * ‖x‖))]
    have hq0 : 0 ≤ q 0 := hq.1
    have hq1 : q 0 ≤ 1 := hq.2.1
    rw [hGq]
    calc |ωt q| * (1 + |Real.log ((P 0 - q 0) ^ 2 + (P 1 - q 1) ^ 2)|) * q 0
        = q 0 ^ 2 * (|ω (T q)| * (1 + |Real.log ((P 0 - q 0) ^ 2 + (P 1 - q 1) ^ 2)|)) := by
          simp only [ωt, abs_mul, abs_of_nonneg hq0]
          ring
      _ ≤ 1 * (A * (1 + ‖T q‖ ^ β)⁻¹ * (3 * Lx)) := by
          apply mul_le_mul (by nlinarith) _ (by positivity) zero_le_one
          exact mul_le_mul hωb hlogd (by positivity) (by positivity)
      _ = 3 * Lx * A * (1 + ‖T q‖ ^ β)⁻¹ := by ring
  -- Integrability of the majorant and its integral.
  have hhmeas : Measurable h := by
    simp only [h]
    fun_prop
  have hGint : Integrable G := by
    refine Integrable.const_mul ?_ _
    refine IntegrableOn.integrable_indicator ?_ Metric.isClosed_closedBall.measurableSet
    refine Measure.integrableOn_of_bounded (M := 1) measure_closedBall_lt_top.ne
      hhmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 q)]
    exact hh1 q
  have hGval : ∫ q, G q ≤ 3 * Lx * A * (2 * π * (c ^ β * (c * S) ^ (2 - β) / (2 - β))) := by
    simp only [G]
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have htr : (∫ q, (Metric.closedBall w (c * S)).indicator h q) =
        ∫ v : ℝ^2, (Metric.closedBall (0 : ℝ^2) (c * S)).indicator
          (fun v ↦ (1 + (‖v‖ / c) ^ β)⁻¹) v := by
      rw [← integral_add_right_eq_self (fun q ↦ (Metric.closedBall w (c * S)).indicator h q) w]
      congr 1
      funext v
      by_cases hv : ‖v‖ ≤ c * S
      · rw [Set.indicator_of_mem (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv),
          Set.indicator_of_mem (by simpa using hv)]
        simp [h]
      · rw [Set.indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv),
          Set.indicator_of_notMem (by simpa using hv)]
    rw [htr]
    exact Euler.Cylinder.integral_closedBall_inv_one_add_rpow_le hc (by positivity) hβ1
  have hint : (∫ q in closedMeridianRectangle (-1) 1,
      |ωt q| * (1 + |Real.log ((P 0 - q 0) ^ 2 + (P 1 - q 1) ^ 2)|) * q 0) ≤ ∫ q, G q := by
    refine (integral_mono_of_nonneg ?_ hGint.integrableOn ?_).trans
      (setIntegral_le_integral hGint (Filter.Eventually.of_forall hG0))
    · refine (ae_restrict_iff' (measurableSet_closedMeridianRectangle (-1) 1)).2
        (Filter.Eventually.of_forall fun q hq ↦ ?_)
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) hq.1
    · exact (ae_restrict_iff' (measurableSet_closedMeridianRectangle (-1) 1)).2
        (Filter.Eventually.of_forall hG)
  -- Arithmetic.
  have hpow : c ^ β * (c * S) ^ (2 - β) = c ^ 2 * S ^ (2 - β) := by
    rw [Real.mul_rpow hc.le hS.le, ← mul_assoc, ← Real.rpow_add hc]
    norm_num
  have hβ2 : 1 ≤ 2 - β := by linarith
  have hfrac : c ^ 2 * S ^ (2 - β) / (2 - β) ≤ c ^ 2 * S ^ (2 - β) :=
    div_le_self (by positivity) hβ2
  have hc2 : 0 < c ^ 2 := by positivity
  have : c ^ 2 * |φ x| ≤ c ^ 2 * (12 * π * A * Lx * S ^ (2 - β)) := by
    calc c ^ 2 * |φ x| ≤ 2 * ∫ q, G q := key.trans (by linarith [hint])
      _ ≤ 2 * (3 * Lx * A * (2 * π * (c ^ 2 * S ^ (2 - β) / (2 - β)))) := by
          rw [← hpow]
          linarith [hGval]
      _ ≤ 2 * (3 * Lx * A * (2 * π * (c ^ 2 * S ^ (2 - β)))) := by
          gcongr
      _ = c ^ 2 * (12 * π * A * Lx * S ^ (2 - β)) := by ring
  have := le_of_mul_le_mul_left this hc2
  simpa [Lx, mul_comm, mul_assoc, mul_left_comm] using this

end

end Euler.BoundaryBlowup
