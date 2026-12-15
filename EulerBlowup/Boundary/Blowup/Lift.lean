/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.StreamExistence
public import PDE.Fluid.Euler.Axisymmetric.StreamRegularityPeriodic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import EulerBlowup.Boundary.Velocity.MainTerms

/-!
# Fields near the wall seen in the meridian plane

## Motivation

The rescaled solution lives in the half-plane of the wall coordinates. How is a field of these
coordinates carried to a field on the meridian plane of the cylinder, periodic in `z`, with the
regularity and the symmetries that a classical axisymmetric solution and the data of
`FiniteTimeBlowup` need? (step 6 of the Euler outline, question `bb-steps`)

## The idea

A field `f` of the wall coordinates `x = z`, `y = 1 - r` is carried to the meridian plane of
`(r, z)` by its periodized cell profile, `cellLift f (r, z) = G(r², z)` with
`G = periodizeZ 2 (cellProfile 1 f)`: for `0 ≤ r ≤ 1` and `|z| ≤ 1` this is `f(z, 1 - r)` when
`f` vanishes on the closed upper half-plane outside the disk of radius `1/8` (`cellLift_eq`),
it depends on `r` through `r²`, so `r ↦ r G(r², z)` is odd in `r`, and it has period `2` in `z`.
These are the fields of the physical solution in `LiftSolution.lean`.

Near a point `p₀` the periodization is a translate by the shift `d = z₀ - (z₀ mod 2)` of the
period containing `z₀ = p₀ 1`, uniformly in the profile (`eventually_periodizeZ_eq`), so
`cellLift f p = ζ(p 1 - d) η(r²) f(p 1 - d, 1 - |r|)` near `p₀` for every `f`
(`eventually_cellLift_eq`), with the cutoffs `ζ` and `η` of the cell profile. Hence `cellLift`
keeps the joint `C¹` regularity of a family of fields (`contDiffOn_cellLift`) and the smoothness
of a field (`contDiff_cellLift`).

The data of `FiniteTimeBlowup` must vanish near `r = -1` as well, so they are not odd in `r`: the
representatives `wallSwirlData` and `wallVorticityData` are the lifts multiplied by a smooth step
that vanishes for `r ≤ 1/4`.

## Main results

* `cellLift f` (definition, **construction**): the periodized cell profile of `f` at `(r², z)`;
  `periodShift z₀` is the shift `d` of the period of `z₀`.
* `cellLift_eq`, `cellLift_eq_zero`, `cellLift_eq_zero_of_far`: the lift is `f(z, 1 - r)` for
  `0 ≤ r ≤ 1`, `|z| ≤ 1`; it vanishes for `0 ≤ r < 7/8`; and it vanishes within one period at
  distance at least `1/8` from the wall point when `f` vanishes outside the disk of radius `1/16`
  (**all** fields with the stated support).
* `cellLift_eq_zero_of_abs_eq_one`: the lift of every field vanishes on the lines `|z| = 1`.
* `eventually_cellLift_eq`: the formula of the lift near a point, for all fields at once.
* `contDiffOn_cellLift`, `contDiff_cellLift`: the lift of a jointly `C¹` family is jointly `C¹`,
  and the lift of a smooth field is smooth.
* `cellLift_coordinateReflection`, `cellLift_add`, `cellLift_axialReflection_of_odd`,
  `cellLift_axialReflection_of_even`: the lift is even in `r`, has period `2` in `z`, and is odd
  or even in `z` when `f` is odd or even in `x`.
* `wallSwirlData a`, `wallVorticityData g` (definitions): the data `u^θ₀ = a(z, 1 - r)/r` and
  `ω^θ₀ = r ω(z, 1 - r)` with the step in `r`. They are smooth (`contDiff_wallSwirlData`,
  `contDiff_wallVorticityData`), even and odd in `z` (`wallSwirlData_even`,
  `wallVorticityData_odd`), periodic (`wallSwirlData_add`, `wallVorticityData_add`), vanish away
  from the wall point (`wallSwirlData_eq_zero`, `wallVorticityData_eq_zero`) and agree with the
  lifts on `0 ≤ r ≤ 1` (`wallSwirlData_eq`, `wallVorticityData_eq`).
* `eventually_periodizeZ_eq`, `periodizeZ_neg_of_even`: the periodization near a point, and its
  parity.

## Relations

The cell profile `cellProfile` with its cutoffs `axialCellCutoff`, `axisCutoff` is in
`StreamExistence.lean`; the periodization `periodizeZ` is in PDEAtlas.
`LiftSolution.lean` builds the classical solution of the cylinder from `cellLift` and uses the
data `wallSwirlData`, `wallVorticityData` for the statement `FiniteTimeBlowup`
(`Interfaces/Statements.lean`).

## What stays open

Nothing in this module. It has no equation: that the lifted fields solve the Euler equations is
proved in `LiftSolution.lean`.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Euler.Cylinder PDE.Common EuclideanSpace
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### Periodization near a point -/

/-- **The periodization is a translate near every point, uniformly in the profile.** For profiles
vanishing for `|z| > a`, `a < L/2`, near `z₀` the periodization is `G(s, z - d)` with
`d = z₀ - (z₀ mod L)`. -/
theorem eventually_periodizeZ_eq {L a : ℝ} (hL : 0 < L) (ha0 : 0 ≤ a) (ha : a < L / 2)
    (z₀ : ℝ) :
    ∀ᶠ z in 𝓝 z₀, ∀ G : ℝ × ℝ → ℝ, (∀ s z, a < |z| → G (s, z) = 0) → ∀ s : ℝ,
      periodizeZ hL G (s, z) = G (s, z - (z₀ - toIcoMod hL (-(L / 2)) z₀)) := by
  set w := toIcoMod hL (-(L / 2)) z₀ with hwdef
  set d := z₀ - w with hddef
  by_cases h : w = -(L / 2)
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, d = n • L := ⟨_, self_sub_toIcoMod hL (-(L / 2)) z₀⟩
    rw [zsmul_eq_mul] at hn
    have hd : d = z₀ + L / 2 := by rw [hddef, h]; ring
    filter_upwards [Ioo_mem_nhds (show z₀ - (L / 2 - a) < z₀ by linarith)
      (show z₀ < z₀ + (L / 2 - a) by linarith)] with z hz G hG s
    have hR : G (s, z - d) = 0 := hG _ _ (by rw [lt_abs]; right; linarith [hz.2])
    rw [hR]
    simp only [periodizeZ]
    apply hG
    by_cases hqz : z₀ ≤ z
    · have : toIcoMod hL (-(L / 2)) z = z - d := by
        rw [toIcoMod_eq_iff]
        refine ⟨⟨by linarith, by linarith [hz.2]⟩, n, ?_⟩
        rw [zsmul_eq_mul, ← hn]
        ring
      rw [this, lt_abs]
      right
      linarith [hz.2]
    · rw [not_le] at hqz
      have : toIcoMod hL (-(L / 2)) z = z - d + L := by
        rw [toIcoMod_eq_iff]
        refine ⟨⟨by linarith [hz.1], by linarith⟩, n - 1, ?_⟩
        rw [zsmul_eq_mul]
        push_cast
        rw [sub_mul, ← hn]
        ring
      rw [this, lt_abs]
      left
      linarith [hz.1]
  · filter_upwards [toIcoMod_eventuallyEq hL h] with z hz G _ s
    simp only [periodizeZ]
    rw [hz]

/-- The periodization of a profile even in `z` vanishing for `|z| > a`, `a < L/2`, is even. -/
theorem periodizeZ_neg_of_even {L a : ℝ} (hL : 0 < L) {G : ℝ × ℝ → ℝ}
    (hG : ∀ s z, a < |z| → G (s, z) = 0) (ha : a < L / 2)
    (heven : ∀ s z, G (s, -z) = G (s, z)) (s z : ℝ) :
    periodizeZ hL G (s, -z) = periodizeZ hL G (s, z) := by
  simp only [periodizeZ]
  set w := toIcoMod hL (-(L / 2)) z
  have hw := toIcoMod_mem_Ico hL (-(L / 2)) z
  obtain ⟨n, hn⟩ : ∃ n : ℤ, z - w = n • L := ⟨_, self_sub_toIcoMod hL (-(L / 2)) z⟩
  rw [zsmul_eq_mul] at hn
  by_cases h : w = -(L / 2)
  · have h1 : G (s, w) = 0 := hG s w (by rw [h, abs_neg, abs_of_pos (by linarith)]; linarith)
    have h2 : toIcoMod hL (-(L / 2)) (-z) = -(L / 2) := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨le_rfl, by linarith⟩, 1 - n, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      have : z = w + n * L := by linarith
      rw [this, h]
      ring
    rw [h1, h2]
    exact hG s _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  · have hw' : -(L / 2) < w := lt_of_le_of_ne hw.1 (Ne.symm h)
    have h2 : toIcoMod hL (-(L / 2)) (-z) = -w := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨by linarith [hw.2], by linarith⟩, -n, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      linarith
    rw [h2, heven]

/-! ### The cell lift -/

/-- The shift `d = z₀ - (z₀ mod 2)` of the period of `z₀`, a multiple of `2`. -/
def periodShift (z₀ : ℝ) : ℝ :=
  z₀ - toIcoMod two_pos (-(2 / 2)) z₀

/-- The period shift is a multiple of `2`. -/
theorem exists_periodShift_eq (z₀ : ℝ) : ∃ n : ℤ, periodShift z₀ = n * 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, z₀ - toIcoMod two_pos (-(2 / 2)) z₀ = n • (2 : ℝ) :=
    ⟨_, self_sub_toIcoMod two_pos (-(2 / 2)) z₀⟩
  exact ⟨n, by rw [periodShift, hn, zsmul_eq_mul]⟩

/-- The representative `z₀ - d` lies in `[-1, 1)`. -/
theorem sub_periodShift_mem (z₀ : ℝ) : z₀ - periodShift z₀ ∈ Ico (-1 : ℝ) 1 := by
  have h := toIcoMod_mem_Ico two_pos (-(2 / 2 : ℝ)) z₀
  have he : z₀ - periodShift z₀ = toIcoMod two_pos (-(2 / 2)) z₀ := by
    rw [periodShift]; ring
  rw [he]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The cell lift** of a field `f` of the wall coordinates: the periodized cell profile of `f`
at `(r², z)`. -/
def cellLift (f : ℝ^2 → ℝ) (p : ℝ^2) : ℝ :=
  periodizeZ two_pos (cellProfile 1 f) (p 0 ^ 2, p 1)

/-- The cell profile vanishes for `|z| > 3/4`. -/
theorem cellProfile_eq_zero_of_lt (f : ℝ^2 → ℝ) (s z : ℝ) (hz : 3 / 4 < |z|) :
    cellProfile 1 f (s, z) = 0 :=
  cellProfile_eq_zero 1 f s z hz.le

/-- **The cell lift near a point**, uniformly in the field. -/
theorem eventually_cellLift_eq (p₀ : ℝ^2) : ∀ᶠ p in 𝓝 p₀, ∀ f : ℝ^2 → ℝ,
    cellLift f p = axialCellCutoff (p 1 - periodShift (p₀ 1)) * (axisCutoff (p 0 ^ 2) *
      f (WithLp.toLp 2 ![p 1 - periodShift (p₀ 1), 1 - Real.sqrt (p 0 ^ 2)])) := by
  have h := eventually_periodizeZ_eq two_pos (a := 3 / 4) (by norm_num) (by norm_num) (p₀ 1)
  have hc : Tendsto (fun p : ℝ^2 ↦ p 1) (𝓝 p₀) (𝓝 (p₀ 1)) :=
    (proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.continuousAt
  filter_upwards [hc.eventually h] with p hp f
  rw [cellLift, hp (cellProfile 1 f) (cellProfile_eq_zero_of_lt f) (p 0 ^ 2)]
  simp only [cellProfile, div_one, periodShift]

/-- The cutoff in `z` of the cell profile is smooth. -/
theorem contDiff_axialCellCutoff : ContDiff ℝ ∞ axialCellCutoff :=
  contDiff_modeStep.comp (contDiff_const.add
    ((contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)).div_const _))

/-- The cutoff in `r²` of the cell profile is smooth. -/
theorem contDiff_axisCutoff : ContDiff ℝ ∞ axisCutoff :=
  contDiff_const.sub (contDiff_modeStep.comp (contDiff_const.mul contDiff_id))

/-- The cutoff in `z` is one for `|z| ≤ 1/2`. -/
theorem axialCellCutoff_eq_one {z : ℝ} (hz : |z| ≤ 1 / 2) : axialCellCutoff z = 1 := by
  have : z ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs z, abs_nonneg z]
  exact modeStep_of_le (by nlinarith)

/-- The cutoff in `z` vanishes for `|z| ≥ 3/4`. -/
theorem axialCellCutoff_eq_zero {z : ℝ} (hz : 3 / 4 ≤ |z|) : axialCellCutoff z = 0 := by
  have : 9 / 16 ≤ z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  exact modeStep_of_ge (by nlinarith)

/-- The cutoff in `r²` is one for `r² ≥ 1/8`. -/
theorem axisCutoff_eq_one {s : ℝ} (hs : 1 / 8 ≤ s) : axisCutoff s = 1 := by
  rw [axisCutoff, modeStep_of_ge (by linarith), sub_zero]

/-- The cutoff in `r²` vanishes for `r² ≤ 1/16`. -/
theorem axisCutoff_eq_zero {s : ℝ} (hs : s ≤ 1 / 16) : axisCutoff s = 0 := by
  rw [axisCutoff, modeStep_of_le (by linarith), sub_self]

/-- The vector `(u, v)` as a combination of the unit vectors. -/
theorem toLp_eq_add (u v : ℝ) :
    (WithLp.toLp 2 ![u, v] : ℝ^2) = u • single (0 : Fin 2) (1 : ℝ) + v • single (1 : Fin 2) 1 := by
  ext i
  fin_cases i <;> simp

/-- **The cell lift keeps the joint `C¹` regularity** of a family of fields on `ℝ² × I`: if
`(x, t) ↦ H(x, t)` is `C¹` on `ℝ² × I`, so is `(p, t) ↦ cellLift (H(·, t)) p`. This gives the
regularity in space and time of the lifted solution. Proof: near a point the lift is
`ζ(z - d) η(r²) H((z - d, 1 - |r|), t)` for all fields at once; where `r² < 1/16` the cutoff `η`
vanishes, and elsewhere `|r| = √(r²)` is smooth. -/
theorem contDiffOn_cellLift {H : ℝ^2 → ℝ → ℝ} {I : Set ℝ}
    (hH : ContDiffOn ℝ 1 (fun xt : ℝ^2 × ℝ ↦ H xt.1 xt.2) (univ ×ˢ I)) :
    ContDiffOn ℝ 1 (fun pt : ℝ^2 × ℝ ↦ cellLift (fun x ↦ H x pt.2) pt.1) (univ ×ˢ I) := by
  rintro ⟨p₀, t₀⟩ ⟨-, ht₀⟩
  set d := periodShift (p₀ 1)
  -- near `(p₀, t₀)` the lift is the explicit function `F`, uniformly in the field
  set F : ℝ^2 × ℝ → ℝ := fun pt ↦ axialCellCutoff (pt.1 1 - d) * (axisCutoff (pt.1 0 ^ 2) *
    H (WithLp.toLp 2 ![pt.1 1 - d, 1 - Real.sqrt (pt.1 0 ^ 2)]) pt.2) with hF
  have hev : (fun pt : ℝ^2 × ℝ ↦ cellLift (fun x ↦ H x pt.2) pt.1) =ᶠ[𝓝 (p₀, t₀)] F := by
    have h := (continuous_fst.continuousAt (x := (p₀, t₀))).eventually
      (eventually_cellLift_eq p₀)
    filter_upwards [h] with pt hpt
    exact hpt _
  have hp1 : ContDiff ℝ ∞ (fun pt : ℝ^2 × ℝ ↦ pt.1 1) :=
    (proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hp0 : ContDiff ℝ ∞ (fun pt : ℝ^2 × ℝ ↦ pt.1 0 ^ 2) :=
    ((proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.comp contDiff_fst).pow 2
  suffices hFc : ContDiffWithinAt ℝ 1 F (univ ×ˢ I) (p₀, t₀) from
    hFc.congr_of_eventuallyEq (nhdsWithin_le_nhds hev) hev.eq_of_nhds
  by_cases hs : p₀ 0 ^ 2 < 1 / 16
  -- near the axis the cutoff in `r²` vanishes, so `F = 0` there
  · have hz : F =ᶠ[𝓝 (p₀, t₀)] fun _ ↦ 0 := by
      have hopen : Iio (1 / 16 : ℝ) ∈ 𝓝 (p₀ 0 ^ 2) := Iio_mem_nhds hs
      filter_upwards [hp0.continuous.continuousAt.preimage_mem_nhds hopen] with pt hpt
      simp only [Set.mem_preimage, Set.mem_Iio] at hpt
      simp only [hF, axisCutoff_eq_zero hpt.le, zero_mul, mul_zero]
    exact contDiffWithinAt_const.congr_of_eventuallyEq (nhdsWithin_le_nhds hz) hz.eq_of_nhds
  -- away from the axis `|r| = √(r²)` is smooth, so the change of coordinates
  -- `(r, z, t) ↦ ((z - d, 1 - |r|), t)` is `C¹` and `F` is a product of `C¹` functions
  · push Not at hs
    have hpos : 0 < p₀ 0 ^ 2 := by linarith
    have hsqrt : ContDiffAt ℝ 1 (fun pt : ℝ^2 × ℝ ↦ Real.sqrt (pt.1 0 ^ 2)) (p₀, t₀) :=
      ContDiffAt.comp (p₀, t₀) (Real.contDiffAt_sqrt (n := 1) hpos.ne')
        (hp0.contDiffAt.of_le (by norm_cast))
    have hchart : ContDiffAt ℝ 1 (fun pt : ℝ^2 × ℝ ↦
        ((WithLp.toLp 2 ![pt.1 1 - d, 1 - Real.sqrt (pt.1 0 ^ 2)] : ℝ^2), pt.2)) (p₀, t₀) := by
      simp only [toLp_eq_add]
      refine ContDiffAt.prodMk ?_ contDiffAt_snd
      exact ((hp1.contDiffAt.of_le (by norm_cast)).sub contDiffAt_const).smul contDiffAt_const
        |>.add ((contDiffAt_const.sub hsqrt).smul contDiffAt_const)
    have hmaps : MapsTo (fun pt : ℝ^2 × ℝ ↦
        ((WithLp.toLp 2 ![pt.1 1 - d, 1 - Real.sqrt (pt.1 0 ^ 2)] : ℝ^2), pt.2))
        (univ ×ˢ I) (univ ×ˢ I) := fun pt hpt ↦ ⟨mem_univ _, hpt.2⟩
    have hcomp : ContDiffWithinAt ℝ 1 (fun pt : ℝ^2 × ℝ ↦
        H (WithLp.toLp 2 ![pt.1 1 - d, 1 - Real.sqrt (pt.1 0 ^ 2)]) pt.2) (univ ×ˢ I)
        (p₀, t₀) :=
      ContDiffWithinAt.comp (g := fun xt : ℝ^2 × ℝ ↦ H xt.1 xt.2) (p₀, t₀)
        (hH ((WithLp.toLp 2 ![p₀ 1 - d, 1 - Real.sqrt (p₀ 0 ^ 2)] : ℝ^2), t₀)
        ⟨mem_univ _, ht₀⟩) hchart.contDiffWithinAt hmaps
    have hζ : ContDiffAt ℝ 1 (fun pt : ℝ^2 × ℝ ↦ axialCellCutoff (pt.1 1 - d)) (p₀, t₀) :=
      ((contDiff_axialCellCutoff.comp (hp1.sub contDiff_const)).of_le (by norm_cast)).contDiffAt
    have hη : ContDiffAt ℝ 1 (fun pt : ℝ^2 × ℝ ↦ axisCutoff (pt.1 0 ^ 2)) (p₀, t₀) :=
      ((contDiff_axisCutoff.comp hp0).of_le (by norm_cast)).contDiffAt
    exact hζ.contDiffWithinAt.mul (hη.contDiffWithinAt.mul hcomp)

/-- **The cell lift of a smooth field is smooth.** -/
theorem contDiff_cellLift {f : ℝ^2 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (cellLift f) := by
  have hG := contDiff_periodizeZ two_pos (a := 3 / 4) (cellProfile_eq_zero_of_lt f)
    (by norm_num) (by norm_num) (contDiff_cellProfile 1 hf)
  have hq : ContDiff ℝ ∞ (fun p : ℝ^2 ↦ (p 0 ^ 2, p 1)) :=
    ((proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.pow 2).prodMk
      (proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  exact hG.comp hq

/-- `1 mod 2` in `[-1, 1)` is `-1`. -/
private theorem toIcoMod_one : toIcoMod two_pos (-(2 / 2 : ℝ)) 1 = -1 := by
  rw [toIcoMod_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, 1, ?_⟩
  norm_num

/-- The cell lift vanishes on the lines `|z| = 1`. -/
theorem cellLift_eq_zero_of_abs_eq_one (f : ℝ^2 → ℝ) {p : ℝ^2} (h1 : |p 1| = 1) :
    cellLift f p = 0 := by
  have hw : toIcoMod two_pos (-(2 / 2 : ℝ)) (p 1) = -1 := by
    rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.1 h1 with h | h
    · rw [h, toIcoMod_one]
    · rw [h]
      exact (toIcoMod_eq_self two_pos).2 ⟨by norm_num, by norm_num⟩
  simp only [cellLift, periodizeZ, hw]
  exact cellProfile_eq_zero_of_lt f _ _ (by norm_num)

/-- **The cell lift on the closed cell**: for `0 ≤ r ≤ 1` and `|z| ≤ 1`, if `f` vanishes on the
closed upper half-plane outside the disk of radius `1/8`, then `cellLift f (r, z) = f(z, 1 - r)`.
-/
theorem cellLift_eq {f : ℝ^2 → ℝ} (hf : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 8 ≤ ‖x‖ → f x = 0)
    {p : ℝ^2} (hp0 : 0 ≤ p 0) (hp1 : p 0 ≤ 1) (hz : |p 1| ≤ 1) :
    cellLift f p = f (WithLp.toLp 2 ![p 1, 1 - p 0]) := by
  rcases eq_or_lt_of_le hz with h1 | hz
  · -- at `|z| = 1` both sides vanish
    have h0 : |p 1| ≤ ‖(WithLp.toLp 2 ![p 1, 1 - p 0] : ℝ^2)‖ := by
      simpa using PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 ![p 1, 1 - p 0] : ℝ^2) 0
    rw [cellLift_eq_zero_of_abs_eq_one f h1,
      hf (WithLp.toLp 2 ![p 1, 1 - p 0]) (by simp; linarith) (by linarith)]
  rw [cellLift, periodizeZ_of_abs_lt two_pos (by norm_num; exact hz)]
  simp only [cellProfile, div_one, Real.sqrt_sq hp0]
  set x : ℝ^2 := WithLp.toLp 2 ![p 1, 1 - p 0] with hx
  by_cases hfx : f x = 0
  · rw [hfx]
    ring
  have hx1 : 0 ≤ x 1 := by simp [hx]; linarith
  have hn : ‖x‖ < 1 / 8 := by
    by_contra h
    exact hfx (hf x hx1 (not_lt.1 h))
  have h0 : |p 1| < 1 / 8 := by
    have := (PiLp.norm_apply_le (p := 2) x 0).trans_lt hn
    simpa [hx] using this
  have h1 : 1 - p 0 < 1 / 8 := by
    have h := (PiLp.norm_apply_le (p := 2) x 1).trans_lt hn
    rw [Real.norm_eq_abs] at h
    have := (le_abs_self (x 1)).trans_lt h
    simpa [hx] using this
  rw [axialCellCutoff_eq_one (by linarith), axisCutoff_eq_one (by nlinarith)]
  ring

/-- **The cell lift vanishes off the wall**: for `0 ≤ r < 7/8`, if `f` vanishes on the closed
upper half-plane outside the disk of radius `1/8`, then `cellLift f (r, z) = 0`. -/
theorem cellLift_eq_zero {f : ℝ^2 → ℝ} (hf : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 8 ≤ ‖x‖ → f x = 0)
    {p : ℝ^2} (hp0 : 0 ≤ p 0) (hp : p 0 < 7 / 8) : cellLift f p = 0 := by
  simp only [cellLift, periodizeZ, cellProfile, div_one, Real.sqrt_sq hp0]
  set x : ℝ^2 := WithLp.toLp 2 ![toIcoMod two_pos (-(2 / 2)) (p 1), 1 - p 0] with hx
  have hx1 : 1 / 8 < x 1 := by simp [hx]; linarith
  have hn : 1 / 8 ≤ ‖x‖ := by
    have h := PiLp.norm_apply_le (p := 2) x 1
    rw [Real.norm_eq_abs] at h
    exact hx1.le.trans ((le_abs_self (x 1)).trans h)
  rw [hf x (by linarith) hn]
  ring

/-- The cell lift depends on `r` through `r²`. -/
theorem cellLift_coordinateReflection (f : ℝ^2 → ℝ) (p : ℝ^2) :
    cellLift f (coordinateReflection 0 p) = cellLift f p := by
  simp [cellLift, coordinateReflection_apply_same]

/-- The cell lift has period `2` in `z`. -/
theorem cellLift_add (f : ℝ^2 → ℝ) (p : ℝ^2) :
    cellLift f (p + single 1 2) = cellLift f p := by
  have h := periodizeZ_add two_pos (G := cellProfile 1 f) (p 0 ^ 2) (p 1)
  simpa [cellLift] using h

/-- The cell lift of a field odd in `x` is odd in `z`. -/
theorem cellLift_axialReflection_of_odd {f : ℝ^2 → ℝ}
    (hf : ∀ x, f (coordinateReflection 0 x) = -f x) (p : ℝ^2) :
    cellLift f (axialReflection p) = -cellLift f p := by
  have hodd : ∀ s z, cellProfile 1 f (s, -z) = -cellProfile 1 f (s, z) := fun s z ↦ by
    simp only [cellProfile, div_one]
    have hv : (WithLp.toLp 2 ![-z, 1 - Real.sqrt s] : ℝ^2) =
        coordinateReflection 0 (WithLp.toLp 2 ![z, 1 - Real.sqrt s]) := by
      ext i
      fin_cases i <;> simp [coordinateReflection_apply_same]
    rw [hv, hf, axialCellCutoff, axialCellCutoff, neg_sq]
    ring
  have h := periodizeZ_neg two_pos (a := 3 / 4) (cellProfile_eq_zero_of_lt f) (by norm_num)
    hodd (p 0 ^ 2) (p 1)
  simpa [cellLift] using h

/-- The cell lift of a field even in `x` is even in `z`. -/
theorem cellLift_axialReflection_of_even {f : ℝ^2 → ℝ}
    (hf : ∀ x, f (coordinateReflection 0 x) = f x) (p : ℝ^2) :
    cellLift f (axialReflection p) = cellLift f p := by
  have heven : ∀ s z, cellProfile 1 f (s, -z) = cellProfile 1 f (s, z) := fun s z ↦ by
    simp only [cellProfile, div_one]
    have hv : (WithLp.toLp 2 ![-z, 1 - Real.sqrt s] : ℝ^2) =
        coordinateReflection 0 (WithLp.toLp 2 ![z, 1 - Real.sqrt s]) := by
      ext i
      fin_cases i <;> simp [coordinateReflection_apply_same]
    rw [hv, hf, axialCellCutoff, axialCellCutoff, neg_sq]
  have h := periodizeZ_neg_of_even two_pos (a := 3 / 4) (cellProfile_eq_zero_of_lt f)
    (by norm_num) heven (p 0 ^ 2) (p 1)
  simpa [cellLift] using h

/-! ### The data near the wall -/

/-- A smooth step in `r`: zero for `r ≤ 1/4` and one for `r ≥ 1/2`. -/
def radialStep (r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r - 1)

/-- The step is smooth. -/
theorem contDiff_radialStep : ContDiff ℝ ∞ radialStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The step vanishes for `r ≤ 1/4`. -/
theorem radialStep_eq_zero {r : ℝ} (hr : r ≤ 1 / 4) : radialStep r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is one for `r ≥ 1/2`. -/
theorem radialStep_eq_one {r : ℝ} (hr : 1 / 2 ≤ r) : radialStep r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The swirl `u^θ₀(r, z) = a(z, 1 - r) / r` of data near the wall, with the step that removes the
reflected copy near `r = -1`. -/
def wallSwirlData (a : ℝ^2 → ℝ) (p : ℝ^2) : ℝ :=
  radialStep (p 0) * (cellLift a p / p 0)

/-- The angular vorticity `ω^θ₀(r, z) = r ω(z, 1 - r)` of data near the wall, with the step that
removes the reflected copy near `r = -1`. -/
def wallVorticityData (g : ℝ^2 → ℝ) (p : ℝ^2) : ℝ :=
  radialStep (p 0) * (p 0 * cellLift g p)

/-- The swirl of smooth data is smooth. -/
theorem contDiff_wallSwirlData {a : ℝ^2 → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (wallSwirlData a) := by
  refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
  by_cases hp : p 0 < 1 / 4
  · have hev : wallSwirlData a =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [(contDiff_apply_coord 0).continuous.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hp)] with q hq
      simp only [Set.mem_preimage, Set.mem_Iio] at hq
      simp [wallSwirlData, radialStep_eq_zero hq.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hp
    exact ((contDiff_radialStep.comp (contDiff_apply_coord 0)).contDiffAt).mul
      ((contDiff_cellLift ha).contDiffAt.div (contDiff_apply_coord 0).contDiffAt (by
        change p 0 ≠ 0
        linarith))

/-- The vorticity of smooth data is smooth. -/
theorem contDiff_wallVorticityData {g : ℝ^2 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (wallVorticityData g) :=
  (contDiff_radialStep.comp (contDiff_apply_coord 0)).mul
    ((contDiff_apply_coord 0).mul (contDiff_cellLift hg))

/-- The swirl of data even in `x` is even in `z`. -/
theorem wallSwirlData_even {a : ℝ^2 → ℝ} (ha : ∀ x, a (coordinateReflection 0 x) = a x) :
    IsEvenUnderCoordinateReflection 1 (wallSwirlData a) := fun p ↦ by
  have h := cellLift_axialReflection_of_even ha p
  simp only [axialReflection] at h
  simp only [wallSwirlData, h,
    coordinateReflection_apply_of_ne (1 : Fin 2) (0 : Fin 2) (by decide)]

/-- The vorticity of data odd in `x` is odd in `z`. -/
theorem wallVorticityData_odd {g : ℝ^2 → ℝ} (hg : ∀ x, g (coordinateReflection 0 x) = -g x) :
    IsOddUnderCoordinateReflection 1 (wallVorticityData g) := fun p ↦ by
  have h := cellLift_axialReflection_of_odd hg p
  simp only [axialReflection] at h
  simp only [wallVorticityData, h,
    coordinateReflection_apply_of_ne (1 : Fin 2) (0 : Fin 2) (by decide)]
  ring

/-- The swirl of the data has period `2` in `z`. -/
theorem wallSwirlData_add (a : ℝ^2 → ℝ) (p : ℝ^2) :
    wallSwirlData a (p + single 1 2) = wallSwirlData a p := by
  simp [wallSwirlData, cellLift_add]

/-- The vorticity of the data has period `2` in `z`. -/
theorem wallVorticityData_add (g : ℝ^2 → ℝ) (p : ℝ^2) :
    wallVorticityData g (p + single 1 2) = wallVorticityData g p := by
  simp [wallVorticityData, cellLift_add]

/-- **The lift vanishes away from the wall point within one period**: for `r > 0`, `|z| ≤ 1` and
`(r - 1)² + z² ≥ 1/64`, if `f` vanishes outside the disk of radius `1/16`, then
`cellLift f (r, z) = 0`. -/
theorem cellLift_eq_zero_of_far {f : ℝ^2 → ℝ} (hf : ∀ x : ℝ^2, 1 / 16 ≤ ‖x‖ → f x = 0)
    {p : ℝ^2} (hp0 : 0 < p 0) (hz : |p 1| ≤ 1) (hfar : 1 / 64 ≤ (p 0 - 1) ^ 2 + p 1 ^ 2) :
    cellLift f p = 0 := by
  rcases eq_or_lt_of_le hz with h1 | h1
  · exact cellLift_eq_zero_of_abs_eq_one f h1
  · rw [cellLift, periodizeZ_of_abs_lt two_pos (by norm_num; exact h1)]
    simp only [cellProfile, div_one, Real.sqrt_sq hp0.le]
    set x : ℝ^2 := WithLp.toLp 2 ![p 1, 1 - p 0] with hx
    have hn : 1 / 8 ≤ ‖x‖ := by
      have hsq : ‖x‖ ^ 2 = p 1 ^ 2 + (1 - p 0) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [hx]
      nlinarith [norm_nonneg x]
    rw [hf x (by linarith)]
    ring

/-- **The data vanish away from the wall point within one period**: for every real `r`, `|z| ≤ 1`
and `(r - 1)² + z² ≥ 1/64`. -/
theorem wallSwirlData_eq_zero {a : ℝ^2 → ℝ} (ha : ∀ x : ℝ^2, 1 / 16 ≤ ‖x‖ → a x = 0)
    {p : ℝ^2} (hz : |p 1| ≤ 1) (hfar : 1 / 64 ≤ (p 0 - 1) ^ 2 + p 1 ^ 2) :
    wallSwirlData a p = 0 := by
  by_cases hp : p 0 ≤ 1 / 4
  · simp [wallSwirlData, radialStep_eq_zero hp]
  · push Not at hp
    simp [wallSwirlData, cellLift_eq_zero_of_far ha (by linarith) hz hfar]

/-- **The data vanish away from the wall point within one period**: for every real `r`, `|z| ≤ 1`
and `(r - 1)² + z² ≥ 1/64`. -/
theorem wallVorticityData_eq_zero {g : ℝ^2 → ℝ} (hg : ∀ x : ℝ^2, 1 / 16 ≤ ‖x‖ → g x = 0)
    {p : ℝ^2} (hz : |p 1| ≤ 1) (hfar : 1 / 64 ≤ (p 0 - 1) ^ 2 + p 1 ^ 2) :
    wallVorticityData g p = 0 := by
  by_cases hp : p 0 ≤ 1 / 4
  · simp [wallVorticityData, radialStep_eq_zero hp]
  · push Not at hp
    simp [wallVorticityData, cellLift_eq_zero_of_far hg (by linarith) hz hfar]

/-- On the closed strip `0 ≤ r ≤ 1` the swirl of the data is the lift divided by `r`. -/
theorem wallSwirlData_eq {a : ℝ^2 → ℝ} (ha : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 8 ≤ ‖x‖ → a x = 0)
    {p : ℝ^2} (hp0 : 0 ≤ p 0) : wallSwirlData a p = cellLift a p / p 0 := by
  by_cases hp : 1 / 2 ≤ p 0
  · simp [wallSwirlData, radialStep_eq_one hp]
  · push Not at hp
    simp [wallSwirlData, cellLift_eq_zero ha hp0 (by linarith)]

/-- On the closed strip `0 ≤ r ≤ 1` the vorticity of the data is `r` times the lift. -/
theorem wallVorticityData_eq {g : ℝ^2 → ℝ} (hg : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 8 ≤ ‖x‖ → g x = 0)
    {p : ℝ^2} (hp0 : 0 ≤ p 0) : wallVorticityData g p = p 0 * cellLift g p := by
  by_cases hp : 1 / 2 ≤ p 0
  · simp [wallVorticityData, radialStep_eq_one hp]
  · push Not at hp
    simp [wallVorticityData, cellLift_eq_zero hg hp0 (by linarith)]

end Euler.BoundaryBlowup
