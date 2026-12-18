/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotScalarOriginParts
import PDE.Analysis.Calculus.ContDiff

/-!
# The angular factor of a potential scalar near a ray, case by case

On rays near the origin a potential scalar depends on a scale `s` and a direction `v ≠ 0`, and its
angular factor can be singular on the axis.
`Breakdown.PotentialShape.ScalarOrigin.Internal.angular_prod_tame` shows that, for an admissible
scalar, the angular factor at `v` times a tame `G` is tame at `(s, v)`, if `G` vanishes near the
axis whenever the spline vanishes on the cells next to it. Tame means differentiable near the point
with a Lipschitz derivative there. `NavierStokes.Unforced.CellReduction.PotScalarOrigin` uses the
result.

## Motivation

Near the origin a potential scalar is studied on rays, as a function of the scale `s` and of
a direction `v ≠ 0`. Its angular factor `e^{iMθ} (1 - x²)^a`, with one more factor `sin ϑ` in
some components, is singular on the axis. In which cases is it regular, and what happens in
the others? This module answers. It serves the potentials of the adjoint defect in the cell
layer, for the clause `adjoint_defect` of the extended certificate (question `unforced`).

## The idea

A function is tame at a point when it is differentiable near the point with a Lipschitz
derivative there. Off the axis the angular factor is `C²`, hence tame. On the axis there are
four good cases: `M = 0` without the sine, where the factor is a polynomial in `x`; the sine
with `|M| = 1`, where `e^{±iθ} sin ϑ = (y₁ ± i y₂)/|y|`; and `a ≥ 1`, without or with the
sine, where the factor is built from the functions `|w|² e^{ij arg w}` of `w = y₁ + i y₂`,
which are tame at every point. The admissibility condition says that in every other case
the spline vanishes on the cells next to the axis. Then the cofactor is zero near the axis,
and so is the product.

## Main results

* **all** `Breakdown.PotentialShape.ScalarOrigin.Internal.angular_prod_tame`: for a scalar
  that is admissible on the axis, a point `(s, v)` with `v ≠ 0`, and a function `G` that is
  tame there and vanishes near it when `v` is on the axis and the spline vanishes on the
  cells next to the axis, the product of the angular factor at `v` and `G` is tame at the
  point.
* **definition** `Breakdown.PotentialShape.angPart` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.PotentialShape.ScalarOrigin.Internal.phaseRing`,
  `Breakdown.PotentialShape.ScalarOrigin.Internal.planeOfPoint`: the angular factor, the function
  `|w|² e^{ij arg w}`, and `y₁ + i y₂`.
* **general lemma** `Breakdown.PotentialShape.ScalarOrigin.Internal.phaseRing_tame`: `phaseRing j`
  is tame at every point of the plane.
* **all** `Breakdown.PotentialShape.ScalarOrigin.Internal.angular_tame_flat`,
  `Breakdown.PotentialShape.ScalarOrigin.Internal.angular_tame_sine`,
  `Breakdown.PotentialShape.ScalarOrigin.Internal.angular_tame_even`,
  `Breakdown.PotentialShape.ScalarOrigin.Internal.angular_tame_odd`,
  `Breakdown.PotentialShape.ScalarOrigin.Internal.angular_tame_off`: the angular factor is
  tame at `v ≠ 0` in the four cases above, and at every `v` off the axis.
* **general lemma** `Breakdown.PotentialShape.ScalarOrigin.Internal.heightRatio_axis`: at a point
  `v ≠ 0` of the axis the height ratio is `1` or `-1`.
* **general lemma** `Breakdown.CellCert.GivenFields.heightRatio_smul` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.GivenFields`),
  `Breakdown.CertCell.pointAngle_smul` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.PotentialShape.ScalarOrigin.Internal.polarSine_smul`: the height ratio, the azimuth and
  `sin ϑ` do not change under `v ↦ s v`, `s > 0`.

There are 11 further lemmas.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.PotScalarOriginParts`, which defines
the tame functions (`Breakdown.PotentialShape.ScalarOrigin.Internal.TameNear`) and their
calculus. Only `NavierStokes.Unforced.CellReduction.PotScalarOrigin` uses the results.

## What stays open

Nothing: the lemmas are proved as stated. The admissibility condition is a hypothesis; a
valid potential series supplies it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Topology
open Filter

noncomputable section

namespace Breakdown

namespace PotentialShape

namespace ScalarOrigin

namespace Internal

open CertCell CertCell.GivenShape
open CellCert.GivenFields (Spline heightRatio weightPoly planePhase_contDiff planePhase_fderiv_localSlope)

section Angular

def planeOfPoint (v : Space) : ℂ := ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I

def planeConj (v : Space) : ℂ := ((v 0 : ℝ) : ℂ) - ((v 1 : ℝ) : ℂ) * Complex.I

def phaseRing (j : ℤ) (w : ℂ) : ℂ :=
  ((‖w‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * Complex.arg w : ℝ) : ℂ) * Complex.I)

theorem pointAngle_eq (v : Space) : pointAngle v = Complex.arg (planeOfPoint v) := rfl

theorem planeOfPoint_contDiff : ContDiff ℝ 2 planeOfPoint := by
  have h0 : ContDiff ℝ 2 (fun y : Space => ((y 0 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 (fun y : Space => ((y 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff
  exact h0.add (h1.mul contDiff_const)

theorem planeConj_contDiff : ContDiff ℝ 2 planeConj := by
  have h0 : ContDiff ℝ 2 (fun y : Space => ((y 0 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 (fun y : Space => ((y 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff
  exact h0.sub (h1.mul contDiff_const)

theorem planeConj_eq (v : Space) :
    planeConj v = (‖planeOfPoint v‖ : ℂ) * Complex.exp (((-Complex.arg (planeOfPoint v) : ℝ) : ℂ) * Complex.I) := by
  have h := congrArg (starRingEnd ℂ) (Complex.norm_mul_exp_arg_mul_I (planeOfPoint v))
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I] at h
  have hc : starRingEnd ℂ (planeOfPoint v) = planeConj v := by
    simp only [planeOfPoint, planeConj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hc] at h
  rw [← h]
  congr 2
  push_cast
  ring

theorem norm_sq_split (v : Space) : ‖v‖ ^ 2 = ‖planeOfPoint v‖ ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, planeOfPoint, Complex.normSq_add_mul_I]
  simp [Real.norm_eq_abs, sq_abs]

theorem one_sub_height {v : Space} (hv : v ≠ 0) :
    1 - heightRatio v ^ 2 = ‖planeOfPoint v‖ ^ 2 / ‖v‖ ^ 2 := by
  have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  rw [eq_div_iff hn, sub_mul, one_mul, heightRatio, div_pow, div_mul_cancel₀ _ hn, norm_sq_split v]
  ring

theorem polarSine_eq {v : Space} (hv : v ≠ 0) : polarSine v = ‖planeOfPoint v‖ / ‖v‖ := by
  rw [polarSine, one_sub_height hv, ← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- At a point `v ≠ 0` of the axis the height ratio is `1` or `-1`. -/
theorem heightRatio_axis {v : Space} (hv : v ≠ 0) (hw : planeOfPoint v = 0) :
    heightRatio v = 1 ∨ heightRatio v = -1 := by
  have h := one_sub_height hv
  rw [hw, norm_zero] at h
  have h2 : (heightRatio v - 1) * (heightRatio v + 1) = 0 := by
    have : heightRatio v ^ 2 = 1 := by
      have : (0 : ℝ) ^ 2 / ‖v‖ ^ 2 = 0 := by simp
      linarith
    linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left
    linarith
  · right
    linarith

theorem polarSine_smul {s : ℝ} (hs : 0 < s) (v : Space) : polarSine (s • v) = polarSine v := by
  rw [polarSine, polarSine, CellCert.GivenFields.heightRatio_smul _ hs]

/-- The function `phaseRing j`, that is `w ↦ |w|² e^{i j arg w}` on `ℂ`, is tame near every point
`w0` of the plane. That is, it is differentiable on a neighbourhood of `w0` and its derivative is
Lipschitz there (`TameNear`). -/
theorem phaseRing_tame (j : ℤ) (w0 : ℂ) : TameNear (phaseRing j) w0 := by
  obtain ⟨K, t, ht, hK⟩ := planePhase_fderiv_localSlope j w0
  have e : phaseRing j = fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((j : ℝ) * Complex.arg w : ℝ) : ℂ)) := by
    funext w
    simp only [phaseRing, mul_comm Complex.I]
  rw [e]
  exact ⟨t, ht, fun q _ => ((planePhase_contDiff j).differentiable (by norm_num)) q, K, hK⟩

theorem angular_tame_flat (ap : ℕ) {v0 : Space} (hv0 : v0 ≠ 0) : TameNear (angPart 0 false ap) v0 := by
  have e : angPart 0 false ap = fun v => (((1 - heightRatio v ^ 2) ^ ap : ℝ) : ℂ) := by
    funext v
    simp [angPart]
  rw [e]
  exact tameNear_of_contDiffAt (contDiffAt_two_ofReal_comp ((contDiffAt_const.sub ((CellCert.GivenFields.height2 hv0).pow 2)).pow ap))

theorem angular_tame_sine (M : ℤ) (hM : M = 1 ∨ M = -1) (ap : ℕ) {v0 : Space} (hv0 : v0 ≠ 0) :
    TameNear (angPart M true ap) v0 := by
  have hq : ContDiffAt ℝ 2 (fun v => (((1 - heightRatio v ^ 2) ^ ap : ℝ) : ℂ)) v0 :=
    contDiffAt_two_ofReal_comp ((contDiffAt_const.sub ((CellCert.GivenFields.height2 hv0).pow 2)).pow ap)
  have hr : ContDiffAt ℝ 2 (fun v : Space => ((‖v‖⁻¹ : ℝ) : ℂ)) v0 :=
    contDiffAt_two_ofReal_comp ((contDiffAt_norm ℝ hv0).inv (norm_ne_zero_iff.2 hv0))
  rcases hM with rfl | rfl
  · refine tameNear_congr (tameNear_of_contDiffAt (hq.mul (planeOfPoint_contDiff.contDiffAt.mul hr))) ?_
    filter_upwards [isOpen_ne.mem_nhds hv0] with v hv
    have hw := Complex.norm_mul_exp_arg_mul_I (planeOfPoint v)
    simp only [angPart, polarSine_eq hv, pointAngle_eq, Int.cast_one, one_mul]
    conv_rhs => rw [← hw]
    push_cast
    ring
  · refine tameNear_congr (tameNear_of_contDiffAt (hq.mul (planeConj_contDiff.contDiffAt.mul hr))) ?_
    filter_upwards [isOpen_ne.mem_nhds hv0] with v hv
    simp only [angPart, polarSine_eq hv, pointAngle_eq, Int.cast_neg, Int.cast_one, neg_one_mul,
      planeConj_eq v]
    push_cast
    ring

theorem angular_tame_even (M : ℤ) {ap : ℕ} (hap : 1 ≤ ap) {v0 : Space} (hv0 : v0 ≠ 0) :
    TameNear (angPart M false ap) v0 := by
  obtain ⟨k, rfl⟩ : ∃ k, ap = k + 1 := ⟨ap - 1, by omega⟩
  have hr : ContDiffAt ℝ 2 (fun v : Space => (((‖v‖ ^ (2 * (k + 1)))⁻¹ : ℝ) : ℂ)) v0 :=
    contDiffAt_two_ofReal_comp (((contDiffAt_norm ℝ hv0).pow _).inv (pow_ne_zero _ (norm_ne_zero_iff.2 hv0)))
  have hc : TameNear (fun w : ℂ => (((‖w‖ ^ 2) ^ k : ℝ) : ℂ) * phaseRing M w) (planeOfPoint v0) :=
    tameNear_mul (tameNear_of_contDiffAt (contDiffAt_ofReal_norm_sq_pow k _)) (phaseRing_tame M _)
  have hcv := tameNear_comp hc (tameNear_of_contDiffAt (planeOfPoint_contDiff.contDiffAt (x := v0)))
  refine tameNear_congr (tameNear_mul (tameNear_of_contDiffAt hr) hcv) ?_
  filter_upwards [isOpen_ne.mem_nhds hv0] with v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp only [angPart, Bool.false_eq_true, ite_false, mul_one, one_sub_height hv, phaseRing, pointAngle_eq]
  push_cast
  simp only [div_pow, ← pow_mul]
  field_simp
  ring

theorem phaseRing_mul_plane (j : ℤ) (w : ℂ) :
    phaseRing (j - 1) w * w = ((‖w‖ ^ 3 : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * Complex.arg w : ℝ) : ℂ) * Complex.I) := by
  calc phaseRing (j - 1) w * w = phaseRing (j - 1) w * ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
    _ = ((‖w‖ ^ 3 : ℝ) : ℂ) * (Complex.exp (((((j - 1 : ℤ) : ℝ) * Complex.arg w : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by
        simp only [phaseRing]
        push_cast
        ring
    _ = ((‖w‖ ^ 3 : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * Complex.arg w : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring

theorem angular_tame_odd (M : ℤ) {ap : ℕ} (hap : 1 ≤ ap) {v0 : Space} (hv0 : v0 ≠ 0) :
    TameNear (angPart M true ap) v0 := by
  obtain ⟨k, rfl⟩ : ∃ k, ap = k + 1 := ⟨ap - 1, by omega⟩
  have hr : ContDiffAt ℝ 2 (fun v : Space => (((‖v‖ ^ (2 * (k + 1) + 1))⁻¹ : ℝ) : ℂ)) v0 :=
    contDiffAt_two_ofReal_comp (((contDiffAt_norm ℝ hv0).pow _).inv (pow_ne_zero _ (norm_ne_zero_iff.2 hv0)))
  have hc : TameNear (fun w : ℂ => (((‖w‖ ^ 2) ^ k : ℝ) : ℂ) * (phaseRing (M - 1) w * w)) (planeOfPoint v0) :=
    tameNear_mul (tameNear_of_contDiffAt (contDiffAt_ofReal_norm_sq_pow k _))
      (tameNear_mul (phaseRing_tame (M - 1) _) (tameNear_of_contDiffAt contDiffAt_id))
  have hcv := tameNear_comp hc (tameNear_of_contDiffAt (planeOfPoint_contDiff.contDiffAt (x := v0)))
  refine tameNear_congr (tameNear_mul (tameNear_of_contDiffAt hr) hcv) ?_
  filter_upwards [isOpen_ne.mem_nhds hv0] with v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp only [angPart, one_sub_height hv, polarSine_eq hv, pointAngle_eq, phaseRing_mul_plane]
  push_cast
  simp only [div_pow, ← pow_mul]
  field_simp
  ring

theorem angular_tame_off (M : ℤ) (ws : Bool) (ap : ℕ) {v0 : Space} (hw0 : planeOfPoint v0 ≠ 0) :
    TameNear (angPart M ws ap) v0 := by
  have hv0 : v0 ≠ 0 := by
    rintro rfl
    exact hw0 (by simp [planeOfPoint])
  have hpc : ContinuousAt planeOfPoint v0 := planeOfPoint_contDiff.continuous.continuousAt
  have hwn : ContDiffAt ℝ 2 (fun v : Space => ‖planeOfPoint v‖) v0 :=
    (contDiffAt_norm ℝ hw0).comp v0 planeOfPoint_contDiff.contDiffAt
  have hinv : ContDiffAt ℝ 2 (fun v : Space => (((‖planeOfPoint v‖ ^ 2)⁻¹ : ℝ) : ℂ)) v0 :=
    contDiffAt_two_ofReal_comp ((hwn.pow 2).inv (pow_ne_zero _ (norm_ne_zero_iff.2 hw0)))
  have hph := tameNear_comp (phaseRing_tame M (planeOfPoint v0))
    (tameNear_of_contDiffAt (planeOfPoint_contDiff.contDiffAt (x := v0)))
  have hq : ContDiffAt ℝ 2 (fun v => ((1 - heightRatio v ^ 2) ^ ap *
      (if ws then ‖planeOfPoint v‖ / ‖v‖ else 1) : ℝ)) v0 := by
    refine ((contDiffAt_const.sub ((CellCert.GivenFields.height2 hv0).pow 2)).pow ap).mul ?_
    cases ws
    · exact contDiffAt_const
    · exact hwn.div (contDiffAt_norm ℝ hv0) (norm_ne_zero_iff.2 hv0)
  refine tameNear_congr (tameNear_mul (tameNear_mul (tameNear_of_contDiffAt hinv) hph)
    (tameNear_of_contDiffAt (contDiffAt_two_ofReal_comp hq))) ?_
  filter_upwards [hpc.eventually (isOpen_ne.mem_nhds hw0)] with v hv
  have hvv : v ≠ 0 := by
    rintro rfl
    exact hv (by simp [planeOfPoint])
  have hn : ‖planeOfPoint v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hs : (if ws then polarSine v else 1) = (if ws then ‖planeOfPoint v‖ / ‖v‖ else 1) := by
    rw [polarSine_eq hvv]
  have hn' : ((‖planeOfPoint v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [angPart, phaseRing, hs, pointAngle_eq]
  push_cast
  field_simp

/-- For an admissible scalar, the angular factor at `v ≠ 0` times a tame function `G` is tame at
`(s, v)`. If `v` is on the axis and the spline vanishes on the cells next to the axis, `G` is
assumed to vanish near the point. Off the axis, or on it with `axisPower ≥ 1`, the angular factor is
tame and `tameNear_mul` applies; on the axis with `axisPower = 0`, either the spline vanishes next
to the axis and the product is zero near the point, or admissibility leaves `M = 0` without the sine
or `|M| = 1` with the sine, where the factor is tame again. -/
theorem angular_prod_tame {M : ℤ} {ws : Bool} {S : PotScalar} (hadm : AxisAdmissible M ws S)
    {Gf : ℝ × Space → ℂ} {p0 : ℝ × Space} (hv0 : p0.2 ≠ 0) (hG : TameNear Gf p0)
    (hvan : AxisCellsVanish S.amp → planeOfPoint p0.2 = 0 → Gf =ᶠ[𝓝 p0] 0) :
    TameNear (fun p => angPart M ws S.axisPower p.2 * Gf p) p0 := by
  have lift : TameNear (angPart M ws S.axisPower) p0.2 →
      TameNear (fun p => angPart M ws S.axisPower p.2 * Gf p) p0 := fun hA =>
    tameNear_mul (tameNear_comp hA (tameNear_of_contDiffAt contDiffAt_snd)) hG
  by_cases hw : planeOfPoint p0.2 = 0
  · by_cases hap : 1 ≤ S.axisPower
    · apply lift
      cases ws
      · exact angular_tame_even M hap hv0
      · exact angular_tame_odd M hap hv0
    · by_cases hax : AxisCellsVanish S.amp
      · refine tameNear_congr (tameNear_of_contDiffAt (contDiffAt_const (c := (0 : ℂ)))) ?_
        filter_upwards [hvan hax hw] with p hp
        simp only [Pi.zero_apply] at hp
        simp [hp]
      · obtain ⟨h1, h2⟩ := hadm
        cases ws
        · have hM : M = 0 := by
            by_contra hM
            rcases h1 hM rfl with h | h
            · exact hap h
            · exact hax h
          subst hM
          exact lift (angular_tame_flat _ hv0)
        · have hM : M = 1 ∨ M = -1 := by
            by_contra hM
            have hM' : |M| ≠ 1 := fun h => hM ((abs_eq zero_le_one).1 h)
            rcases h2 rfl hM' with h | h
            · exact hap h
            · exact hax h
          exact lift (angular_tame_sine M hM _ hv0)
  · exact lift (angular_tame_off M ws S.axisPower hw)

end Angular

end Internal

end ScalarOrigin

end PotentialShape

end Breakdown
