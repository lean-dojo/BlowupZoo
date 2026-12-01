/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.StreamBounds
public import PDE.Fluid.Euler.Axisymmetric.CylinderStreamExistence

/-!
# The rescaled stream function from the stream function of the cylinder, and its uniqueness

## Motivation

The velocity of the Euler system near the wall is defined through the stream function of the
cell, the solution of an elliptic problem with variable coefficients. How is a stream function
of the cylinder carried to the cell, and is the stream function of the cell determined by the
vorticity? (step 1 of the Euler outline, the local theory near the wall; question `bb-euler`)

## The idea

A rescaled vorticity `ω` (Part I (6.13)) is odd in `x` on the upper half-plane and vanishes
there outside the disk `|x| < 1/(2 C_l)`. The physical point of `(x, y)` is
`(r, z) = (1 - C_l y, C_l x)` (`physicalPoint`, the inverse of `rescaledPoint`). If `φ̃` is a
stream function of the cylinder with period `2`, odd in `z`, for an angular vorticity `ω^θ` with
`ω^θ = r ω` at the physical points of the rescaled domain, then
`φ(x, y) = C_l⁻² φ̃(1 - C_l y, C_l x)` is a rescaled stream function of `ω`
(`isRescaledStream_of_isStreamFunction`), by the identity `streamOperator_unscaled` between the
two elliptic operators.

The physical vorticity profile is `Ω(s, z) = ω(z / C_l, (1 - √s) / C_l)`, cut off away from the
axis and in `|z| ≥ 3/4` (`cellProfile`), to be extended `2`-periodically in `z` and
odd-symmetrized; the stream function is then the rescaling of the physical stream function
`r Ψ(r², z)` of `Euler.Cylinder.exists_isStreamFunction`. The cutoffs are one on the support of
`ω`, so the odd periodic profile at `(r², z)` is `ω(z / C_l, (1 - r) / C_l)` (`cellProfile_eval`).
Uniqueness is the comparison principle on the physical rectangle
`D₁ = {0 ≤ r ≤ 1, |z| ≤ 1}`: the difference of two rescaled stream functions of the same
vorticity solves the homogeneous equation and vanishes on the boundary of `D₁`.

## Main results

* `physicalPoint`: the map `(x, y) ↦ (1 - C_l y, C_l x)` (definition), with
  `physicalPoint_rescaledPoint`, `rescaledPoint_physicalPoint` (the two maps are inverse, **all**
  `C_l ≠ 0`) and `contDiff_physicalPoint`.
* `axialCellCutoff`, `axisCutoff`, `cellProfile`: the cutoffs in `z` and in `s = r²` and the
  physical vorticity profile of a rescaled vorticity (definitions).
* `contDiff_cellProfile`, `cellProfile_eq_zero`, `cellProfile_eval`: the profile of a smooth
  vorticity is smooth, it vanishes for `|z| ≥ 3/4`, and the odd part of a function that agrees
  with it for `|z| < 5/4` is `ω(z / C_l, (1 - r) / C_l)` at `(r², z)`, `0 < r < 1`, `|z| < 1`
  (**all** scales and vorticities; the last for `C_l > 0` and vorticities that are odd in `x`
  and vanish outside the disk).
* `isRescaledStream_of_isStreamFunction`: a `C²` stream function of the cylinder with period
  `2`, odd in `z`, gives a rescaled stream function (**all** scales `C_l > 0`).
* `IsRescaledStream.eqOn`: two rescaled stream functions of the same vorticity agree on the
  closed cell (**all** scales `C_l > 0`).

## Relations

`rescaledPoint`, `closedRescaledCell`, `streamOperator_unscaled` and
`IsRescaledStream.eq_zero_on_boundary` are from `StreamBounds.lean`. The stream function of the
cylinder (`Euler.Cylinder.IsStreamFunction`) and the comparison principle
`Euler.Cylinder.nonneg_of_streamOperator_nonneg_of_isCompact` are from PDEAtlas.

`LocalTheory/CellStream.lean` proves the existence of the stream function of the cell from
`cellProfile`, `cellProfile_eval` and `isRescaledStream_of_isStreamFunction`
(`exists_physicalStream_of_contDiffOn`, `exists_isRescaledStream_of_contDiffOn`).
`LocalTheory/PhysicalStream.lean` uses the uniqueness `IsRescaledStream.eqOn`. The lift of the
solution near the wall to the cylinder (`Blowup/Lift.lean`, `Blowup/LiftSolution.lean`) is built
on `physicalPoint`, the two cutoffs and `cellProfile`.

## What stays open

Existence of a rescaled stream function is not stated in this module: it is
`exists_isRescaledStream_of_contDiffOn` of `LocalTheory/CellStream.lean`, for vorticities of
class `C⁶`. Uniqueness is on the closed cell only.
-/

@[expose] public section

open PDE (laplacian partialDeriv)

open PDE (laplacian_sub)

open PDE (partialDeriv_sub)

namespace Euler.BoundaryBlowup

open EuclideanSpace Set Filter Euler.Cylinder Boussinesq.BoundaryBlowup
open scoped Topology

set_option linter.missingDocs true

noncomputable section

/-- The physical meridian point `(1 - C_l y, C_l x)` of the rescaled point `x = (x, y)`. -/
def physicalPoint (scale : ℝ) (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![1 - scale * x 1, scale * x 0]

/-- The physical point of the rescaled point of `p` is `p`. -/
theorem physicalPoint_rescaledPoint {scale : ℝ} (hc : scale ≠ 0) (p : ℝ^2) :
    physicalPoint scale (rescaledPoint scale p) = p := by
  ext i
  fin_cases i
  · simp [physicalPoint]
    field_simp
    ring
  · simp [physicalPoint]
    field_simp

/-- The rescaled point of the physical point of `x` is `x`. -/
theorem rescaledPoint_physicalPoint {scale : ℝ} (hc : scale ≠ 0) (x : ℝ^2) :
    rescaledPoint scale (physicalPoint scale x) = x := by
  ext i
  fin_cases i <;> simp [physicalPoint] <;> field_simp

/-- The physical point is a smooth function of the rescaled point. -/
theorem contDiff_physicalPoint (scale : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (physicalPoint scale) := by
  have h : physicalPoint scale = fun x : ℝ^2 ↦
      (1 - scale * x 1) • single (0 : Fin 2) (1 : ℝ) + (scale * x 0) • single (1 : Fin 2) 1 := by
    funext x
    ext i
    fin_cases i <;> simp [physicalPoint]
  rw [h]
  exact ((contDiff_const.sub (contDiff_const.mul
    (proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)).smul contDiff_const).add
    ((contDiff_const.mul (proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).smul contDiff_const)

/-- The cutoff `z ↦ χ(1 + 16 (z² - 1/4)/5)`: one for `|z| ≤ 1/2`, zero for `|z| ≥ 3/4`. -/
def axialCellCutoff (z : ℝ) : ℝ :=
  modeStep (1 + 16 * (z ^ 2 - 1 / 4) / 5)

/-- The cutoff `s ↦ 1 - χ(16 s)`: zero for `s ≤ 1/16`, one for `s ≥ 1/8`. -/
def axisCutoff (s : ℝ) : ℝ :=
  1 - modeStep (16 * s)

/-- The physical vorticity profile `(s, z) ↦ ω(z / C_l, (1 - √s) / C_l)`, cut off away from the
axis and in `|z| ≥ 3/4`. -/
def cellProfile (scale : ℝ) (ω : ℝ^2 → ℝ) (q : ℝ × ℝ) : ℝ :=
  axialCellCutoff q.2 * (axisCutoff q.1 *
    ω (WithLp.toLp 2 ![q.2 / scale, (1 - Real.sqrt q.1) / scale]))

/-- The cell profile is smooth. -/
theorem contDiff_cellProfile (scale : ℝ) {ω : ℝ^2 → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) :
    ContDiff ℝ (⊤ : ℕ∞) (cellProfile scale ω) := by
  have hζ : ContDiff ℝ (⊤ : ℕ∞) axialCellCutoff :=
    contDiff_modeStep.comp (contDiff_const.add
      ((contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)).div_const _))
  have hη : ContDiff ℝ (⊤ : ℕ∞) axisCutoff :=
    contDiff_const.sub (contDiff_modeStep.comp (contDiff_const.mul contDiff_id))
  have hvec : ∀ u v : ℝ, (WithLp.toLp 2 ![u, v] : ℝ^2) =
      u • single (0 : Fin 2) (1 : ℝ) + v • single (1 : Fin 2) 1 := by
    intro u v
    ext i
    fin_cases i <;> simp
  refine (hζ.comp contDiff_snd).mul ?_
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s₀, z₀⟩
  by_cases hs : 0 < s₀
  · have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ Real.sqrt q.1) (s₀, z₀) :=
      (Real.contDiffAt_sqrt hs.ne').comp _ contDiff_fst.contDiffAt
    have hpt : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦
        (WithLp.toLp 2 ![q.2 / scale, (1 - Real.sqrt q.1) / scale] : ℝ^2)) (s₀, z₀) := by
      simp only [hvec]
      exact ((contDiff_snd.div_const _).contDiffAt.smul contDiffAt_const).add
        (((contDiffAt_const.sub hsqrt).div_const _).smul contDiffAt_const)
    exact (hη.comp contDiff_fst).contDiffAt.mul (hω.contDiffAt.comp _ hpt)
  · rw [not_lt] at hs
    have hev : (fun q : ℝ × ℝ ↦ axisCutoff q.1 *
        ω (WithLp.toLp 2 ![q.2 / scale, (1 - Real.sqrt q.1) / scale])) =ᶠ[𝓝 (s₀, z₀)]
        fun _ ↦ 0 := by
      have hopen : Iio (1 / 16 : ℝ) ∈ 𝓝 s₀ := Iio_mem_nhds (by linarith)
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hopen] with q hq
      simp only [Set.mem_preimage, Set.mem_Iio] at hq
      have : axisCutoff q.1 = 0 := by
        rw [axisCutoff, modeStep_of_le (by linarith), sub_self]
      rw [this, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The cell profile vanishes for `|z| ≥ 3/4`. -/
theorem cellProfile_eq_zero (scale : ℝ) (ω : ℝ^2 → ℝ) (s z : ℝ) (hz : 3 / 4 ≤ |z|) :
    cellProfile scale ω (s, z) = 0 := by
  have : 9 / 16 ≤ z ^ 2 := by
    have := sq_abs z
    nlinarith [abs_nonneg z]
  rw [cellProfile, axialCellCutoff, modeStep_of_ge (by linarith), zero_mul]

/-- The rescaled vorticity seen from the physical rectangle: for `0 < r < 1` and `|z| < 1`, the
odd periodic cell profile at `(r², z)` is `ω(z / C_l, (1 - r) / C_l)`. -/
theorem cellProfile_eval {scale : ℝ} (hc : 0 < scale) {ω : ℝ^2 → ℝ}
    (hodd : IsTangentiallyOdd ω)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / (2 * scale) ≤ ‖x‖ → ω x = 0) {g : ℝ × ℝ → ℝ}
    (hg : ∀ s z, |z| < 2 - 3 / 4 → g (s, z) = cellProfile scale ω (s, z)) {p : ℝ^2}
    (hp : p ∈ meridianDomain) (hz : |p 1| < 1) :
    (g (p 0 ^ 2, p 1) - g (p 0 ^ 2, -p 1)) / 2 = ω (rescaledPoint scale p) := by
  have hz' : |p 1| < 2 - 3 / 4 := by linarith
  have hzn : |-p 1| < 2 - 3 / 4 := by rwa [abs_neg]
  rw [hg _ _ hz', hg _ _ hzn]
  have hsq : Real.sqrt (p 0 ^ 2) = p 0 := Real.sqrt_sq hp.1.le
  set x := rescaledPoint scale p
  have hx1 : 0 ≤ x 1 := by
    simp only [x, rescaledPoint_apply_one]
    exact div_nonneg (by linarith [hp.2]) hc.le
  have hpt : (WithLp.toLp 2 ![p 1 / scale, (1 - Real.sqrt (p 0 ^ 2)) / scale] : ℝ^2) = x := by
    ext i
    fin_cases i <;> simp [x, hsq]
  have hptn : (WithLp.toLp 2 ![-p 1 / scale, (1 - Real.sqrt (p 0 ^ 2)) / scale] : ℝ^2) =
      PDE.Common.coordinateReflection 0 x := by
    ext i
    fin_cases i
    · simp [x, PDE.Common.coordinateReflection_apply_same, neg_div]
    · simp [x, hsq]
  simp only [cellProfile]
  rw [hpt, hptn, hodd x hx1, axialCellCutoff, axialCellCutoff, neg_sq]
  by_cases hω : ω x = 0
  · rw [hω]
    ring
  -- On the support the cutoffs are one.
  have hnorm : ‖x‖ < 1 / (2 * scale) := by
    by_contra h
    exact hω (hsupp x hx1 (not_lt.1 h))
  have hx0 : |x 0| < 1 / (2 * scale) := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le x 0)
    hnorm
  have hx1' : x 1 < 1 / (2 * scale) := lt_of_le_of_lt ((le_abs_self _).trans
    (by simpa using PiLp.norm_apply_le x 1)) hnorm
  have hz2 : p 1 ^ 2 ≤ 1 / 4 := by
    have : |p 1| < 1 / 2 := by
      have h := hx0
      simp only [x, rescaledPoint_apply_zero, abs_div, abs_of_pos hc] at h
      have h' := mul_lt_mul_of_pos_right h hc
      rwa [div_mul_cancel₀ _ hc.ne', show 1 / (2 * scale) * scale = 1 / 2 by field_simp] at h'
    nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
  have hr : 1 / 2 < p 0 := by
    have h := hx1'
    simp only [x, rescaledPoint_apply_one] at h
    rw [div_lt_iff₀ hc] at h
    have : 1 / (2 * scale) * scale = 1 / 2 := by field_simp
    linarith
  have hζ : modeStep (1 + 16 * (p 1 ^ 2 - 1 / 4) / 5) = 1 := modeStep_of_le (by nlinarith)
  have hη : axisCutoff (p 0 ^ 2) = 1 := by
    rw [axisCutoff, modeStep_of_ge (by nlinarith), sub_zero]
  rw [hζ, hη]
  ring

/-- **From physical to rescaled stream functions.** Let `φ̃` be a `C²` stream function of `ω^θ`
in the cylinder with period `2`, odd in `z` on the whole meridian plane. If `ω` represents the
rescaled vorticity on the rescaled domain, `ω^θ(1 - C_l y, C_l x) = (1 - C_l y) ω(x, y)`, then
`φ(x, y) = C_l⁻² φ̃(1 - C_l y, C_l x)` is a rescaled stream function of `ω`. It reduces
existence in the cell to existence in the cylinder. Proof: `streamOperator_unscaled` gives the
equation, and the wall and axis values, the oddness and the period are those of `φ̃` at the
physical points. -/
theorem isRescaledStream_of_isStreamFunction {c : ℝ} (hc : 0 < c) {ωθ φt ω : ℝ^2 → ℝ}
    (hst : IsStreamFunction 2 ωθ φt) (hφt : ContDiff ℝ 2 φt)
    (hodd : ∀ x, φt (axialReflection x) = -φt x)
    (hω : ∀ x ∈ rescaledDomain c, ωθ (physicalPoint c x) = radius c x * ω x) :
    IsRescaledStream c ω (fun x ↦ φt (physicalPoint c x) / c ^ 2) := by
  set ϕ : ℝ^2 → ℝ := fun x ↦ φt (physicalPoint c x) / c ^ 2
  have hϕ : ContDiff ℝ 2 ϕ :=
    (hφt.comp ((contDiff_physicalPoint c).of_le (by norm_num))).div_const _
  refine ⟨hϕ, ?_, ?_, ?_, ?_⟩
  · -- The rescaled equation.
    intro x hx
    set p := physicalPoint c x
    have hpx : rescaledPoint c p = x := rescaledPoint_physicalPoint hc.ne' x
    have hp0 : p 0 = 1 - c * x 1 := by simp [p, physicalPoint]
    have hpD : p ∈ meridianDomain := by
      refine ⟨?_, ?_⟩ <;> rw [hp0]
      · have := hx.2.2
        rw [lt_div_iff₀ hc] at this
        linarith
      · have := mul_pos hc hx.2.1
        linarith
    have hfun : φt = fun q ↦ c ^ 2 * ϕ (rescaledPoint c q) := by
      funext q
      simp only [ϕ, physicalPoint_rescaledPoint hc.ne']
      field_simp
    have heq := hst.equation hpD
    rw [hfun, streamOperator_unscaled hc.ne' hpD.1.ne' hϕ.contDiffAt, hpx] at heq
    rw [heq, hω x hx]
  · -- The wall and the axis.
    intro x hx
    rcases hx with h | h
    · have : physicalPoint c x = meridianPoint 1 (c * x 0) := by
        ext i
        fin_cases i <;> simp [physicalPoint, h]
      change φt (physicalPoint c x) / c ^ 2 = 0
      rw [this, hst.wall, zero_div]
    · have : physicalPoint c x = meridianPoint 0 (c * x 0) := by
        ext i
        fin_cases i <;> simp [physicalPoint, h, hc.ne']
      change φt (physicalPoint c x) / c ^ 2 = 0
      rw [this, hst.axis, zero_div]
  · -- Oddness in `x`.
    intro x _
    have : physicalPoint c (PDE.Common.coordinateReflection 0 x) =
        axialReflection (physicalPoint c x) := by
      ext i
      fin_cases i <;> simp [physicalPoint, PDE.Common.coordinateReflection_apply_same]
    change φt (physicalPoint c (PDE.Common.coordinateReflection 0 x)) / c ^ 2 =
      -(φt (physicalPoint c x) / c ^ 2)
    rw [this, hodd, neg_div]
  · -- Periodicity in `x`.
    intro x
    have : physicalPoint c (x + single 0 (2 / c)) = axialTranslate 2 (physicalPoint c x) := by
      ext i
      fin_cases i
      · simp [physicalPoint, axialTranslate]
      · simp [physicalPoint, axialTranslate]
        field_simp
    change φt (physicalPoint c (x + single 0 (2 / c))) / c ^ 2 = φt (physicalPoint c x) / c ^ 2
    rw [this, hst.periodic]

/-- The physical point of a point of the closed cell lies in the closed rectangle `D₁`. -/
theorem physicalPoint_mem_closedMeridianRectangle {c : ℝ} (hc : 0 < c) {x : ℝ^2}
    (hx : x ∈ closedRescaledCell c) : physicalPoint c x ∈ closedMeridianRectangle (-1) 1 := by
  have h1 : c * x 1 ≤ 1 := by
    have := hx.2.2
    rwa [le_div_iff₀ hc, mul_comm] at this
  have h2 := abs_le.1 (show |c * x 0| ≤ 1 by
    rw [abs_mul, abs_of_pos hc]
    have := hx.1
    rwa [le_div_iff₀ hc, mul_comm] at this)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [physicalPoint, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> nlinarith [hx.2.1]

/-- **Uniqueness of the rescaled stream function.** Two rescaled stream functions of the same
vorticity at a scale `C_l > 0` agree on the closed cell. So the velocity of the cell is
determined by the vorticity. Proof: in the physical variables the difference `d` and `-d` have
zero stream operator in the open rectangle `D₁` and vanish on its boundary, so both are
nonnegative by the comparison principle. -/
theorem IsRescaledStream.eqOn {c : ℝ} (hc : 0 < c) {ω φ₁ φ₂ : ℝ^2 → ℝ}
    (h₁ : IsRescaledStream c ω φ₁) (h₂ : IsRescaledStream c ω φ₂) :
    Set.EqOn φ₁ φ₂ (closedRescaledCell c) := by
  set d : ℝ^2 → ℝ := fun x ↦ φ₁ x - φ₂ x
  have hd2 : ContDiff ℝ 2 d := h₁.contDiff.sub h₂.contDiff
  have hT2 : ContDiff ℝ 2 (rescaledPoint c) := (contDiff_rescaledPoint c).of_le (by norm_num)
  -- In the physical variables `d` and `-d` are nonnegative on `D₁` by the comparison principle.
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ q ∈ closedMeridianRectangle (-1) 1,
      0 ≤ σ * (c ^ 2 * d (rescaledPoint c q)) := by
    intro σ hσ
    refine nonneg_of_streamOperator_nonneg_of_isCompact (isOpen_meridianRectangle (-1) 1)
      (isCompact_closedMeridianRectangle (-1) 1) (meridianRectangle_subset (-1) 1)
      (fun q hq ↦ hq.1)
      (continuous_const.mul (continuous_const.mul (hd2.comp hT2).continuous)).continuousOn
      (fun q _ ↦ (contDiff_const.mul (contDiff_const.mul (hd2.comp hT2))).contDiffAt)
      (fun q hq ↦ ?_) (fun q hq hqU ↦ ?_)
    -- The stream operator of the difference vanishes in the open rectangle: both stream
    -- functions solve the same equation.
    · have hT := rescaledPoint_mem_rescaledDomain hc hq
      have hφ₁ : ContDiffAt ℝ 2 φ₁ (rescaledPoint c q) := h₁.contDiff.contDiffAt
      have hφ₂ : ContDiffAt ℝ 2 φ₂ (rescaledPoint c q) := h₂.contDiff.contDiffAt
      rw [streamOperator_const_mul, streamOperator_unscaled hc.ne' hq.1.ne' hd2.contDiffAt,
        laplacian_sub φ₁ φ₂ _ hφ₁ hφ₂,
        partialDeriv_sub (hφ₁.differentiableAt two_ne_zero) (hφ₂.differentiableAt two_ne_zero)]
      have e₁ := h₁.equation _ hT
      have e₂ := h₂.equation _ hT
      have : -(laplacian φ₁ (rescaledPoint c q) - laplacian φ₂ (rescaledPoint c q)) +
          c / radius c (rescaledPoint c q) * ((∂[(1 : Fin 2)] φ₁) (rescaledPoint c q) -
            (∂[(1 : Fin 2)] φ₂) (rescaledPoint c q)) +
          c ^ 2 / radius c (rescaledPoint c q) ^ 2 *
            (φ₁ (rescaledPoint c q) - φ₂ (rescaledPoint c q)) = 0 := by
        linear_combination e₁ - e₂
      simp only [d]
      rw [this, mul_zero]
    -- The difference vanishes on the boundary of the rectangle.
    · simp only [d]
      rw [h₁.eq_zero_on_boundary hc hq hqU, h₂.eq_zero_on_boundary hc hq hqU]
      simp
  -- The two signs give `d = 0` at the physical point of `x`.
  intro x hx
  have hq := physicalPoint_mem_closedMeridianRectangle hc hx
  have k₁ := key 1 (Or.inl rfl) _ hq
  have k₂ := key (-1) (Or.inr rfl) _ hq
  rw [rescaledPoint_physicalPoint hc.ne'] at k₁ k₂
  have hc2 : 0 < c ^ 2 := by positivity
  have : d x = 0 := by nlinarith
  simp only [d] at this
  linarith

end

end Euler.BoundaryBlowup
