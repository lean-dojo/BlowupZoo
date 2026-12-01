/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements
import PDE.Analysis.Calculus.FDeriv

/-!
# Functions with a Lipschitz derivative near a point, and a scaling lemma at the origin

A function is tame at a point (`Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.TameAt`) if on
some ball about the point it has a derivative that is Lipschitz. The class contains every function
that is `C²` at the point (`Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.tame_of_contDiffAt`)
and is closed under sums, products of complex functions and compositions.
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOrigin` uses it for the rescaled remainder of a key
field of type two near the origin, and `NavierStokes.Unforced.CertCell.ShapeTypeTwoOriginSplit`
applies `tame_of_slope` to joined splines.

## Motivation

Near the origin a key field of type two is not given by a regular formula in `y`, but after
the removal of a linear part it has the form `f(s v) = s² F(s, v)` with `F` regular in the
scale `s ≥ 0` and the point `v` of a shell. This module provides the class of regular
functions used for `F` and the lemma that returns to `f`. It serves the shape step of the cell
layer (question `unforced`), namely the regularity of the key fields of type two.

## The idea

A function is tame at `y` (`TameAt`) if on some ball about `y` it has a derivative that is
Lipschitz. Tame functions are bounded and Lipschitz on that ball. The class is closed under
sums, differences, negatives, bounded linear maps, compositions and products of complex
functions; it contains every function that is twice continuously differentiable at the point
and every differentiable function whose derivative is Lipschitz on balls. Now let `f(0) = 0`
and `f(s v) = s² F(s, v)` for `s > 0` and `v ≠ 0`. The chain rule gives
`Df(w) = s² DF(s, w / s) ∘ (0, id / s)` for any `s > 0`. If `F` is differentiable with a
Lipschitz derivative near every point of the compact set `[0, ρ] × {1/2 ≤ ‖v‖ ≤ 1}`, then on
this set `DF` is bounded by some `M` and Lipschitz with some constant `L`. With `s = ‖w‖` this
gives `‖Df(w)‖ ≤ M ‖w‖`. For two points `y`, `z` with `‖z‖ ≤ ‖y‖ < ρ` there are two cases. If
`‖y‖ ≤ 2 ‖y - z‖`, the bounds `M ‖y‖` and `M ‖z‖` give `‖Df(y) - Df(z)‖ ≤ 4 M ‖y - z‖`.
Otherwise `‖z‖ ≥ ‖y‖ / 2`, both points are read at the scale `s = ‖y‖`, and the Lipschitz
bound of `DF` gives `L ‖y - z‖`. So `f` is differentiable on the ball of radius `ρ` and `Df`
is Lipschitz on it.

## Main results

* **definition** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.TameAt`: there are
  `r > 0`, a map `f'` and `K ≥ 0` such that on the ball of radius `r` about `y` the function
  `f` has the derivative `f'` and `‖f' z - f' w‖ ≤ K ‖z - w‖`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.tame_of_contDiffAt`,
  `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.tame_of_slope`: a function that is
  twice continuously differentiable at `y` is tame at `y`; a differentiable function whose
  derivative is Lipschitz on every ball about the origin is tame at every point.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.tame_add`,
  `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.tame_mul`,
  `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.tame_comp`,
  `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.tame_pi`: sums, products of complex
  functions and compositions of tame functions are tame; a function with values in `ℂ³` is
  tame if its three components are.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.tame_region`: a tame
  function is differentiable on a neighbourhood of the point and its derivative is Lipschitz there.

And 6 further lemmas: bounds for a tame function on its ball, congruence, negatives,
differences, bounded linear maps, and the norm of the map `w ↦ (0, w / s)`.

## Relations

The module uses only Mathlib and the definitions of
`NavierStokes.Unforced.CertCell.ShapeStatements`. The class and the scaling lemma are used by
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOriginSplit` and
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOrigin`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

namespace TypeTwoNear

section Tame

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The function `f` is tame at `y`: on some ball about `y` it has a derivative `f'` that is
Lipschitz. That is, there are `r > 0`, `f'` and `K ≥ 0` with `HasFDerivAt f (f' z) z` and
`‖f' z - f' w‖ ≤ K * ‖z - w‖` for all `z`, `w` in `Metric.ball y r`. -/
def TameAt (f : E → F) (y : E) : Prop :=
  ∃ r > 0, ∃ f' : E → (E →L[ℝ] F), ∃ K : ℝ, 0 ≤ K ∧ (∀ z ∈ Metric.ball y r, HasFDerivAt f (f' z) z) ∧
    ∀ z ∈ Metric.ball y r, ∀ w ∈ Metric.ball y r, ‖f' z - f' w‖ ≤ K * ‖z - w‖

theorem tame_of_contDiffAt {f : E → F} {y : E} (hf : ContDiffAt ℝ 2 f y) : TameAt f y := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := hf.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have hev : ∀ᶠ z in nhds y, ContDiffAt ℝ 2 f z := hf.eventually (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hev)
  refine ⟨r, hr, fderiv ℝ f, K, K.2, fun z hz =>
    ((show ContDiffAt ℝ 2 f z from (hsub hz).2).differentiableAt (by norm_num)).hasFDerivAt, fun z hz w hw => ?_⟩
  have := hK.dist_le_mul z (hsub hz).1 w (hsub hw).1
  rwa [dist_eq_norm, dist_eq_norm] at this

theorem tame_of_slope {f : E → F} (hd : Differentiable ℝ f)
    (hl : ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ f) (Metric.closedBall 0 R)) (y : E) :
    TameAt f y := by
  obtain ⟨L, hL⟩ := hl (‖y‖ + 1)
  have hsub : Metric.ball y 1 ⊆ Metric.closedBall 0 (‖y‖ + 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_le_norm_add_norm_sub' z y
    linarith
  refine ⟨1, one_pos, fderiv ℝ f, L, L.2, fun z _ => (hd z).hasFDerivAt, fun z hz w hw => ?_⟩
  have := hL.dist_le_mul z (hsub hz) w (hsub hw)
  rwa [dist_eq_norm, dist_eq_norm] at this

theorem tame_congr {f g : E → F} {y : E} (hg : TameAt g y) (h : f =ᶠ[nhds y] g) : TameAt f y := by
  obtain ⟨r, hr, g', K, hK0, h1, h2⟩ := hg
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.1 h
  have sr : Metric.ball y (min r s) ⊆ Metric.ball y r := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨min r s, lt_min hr hs, g', K, hK0, fun z hz => ?_, fun z hz w hw => h2 z (sr hz) w (sr hw)⟩
  have hz' : z ∈ Metric.ball y s := Metric.ball_subset_ball (min_le_right _ _) hz
  have hev : f =ᶠ[nhds z] g :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz') (fun x hx => hsub hx)
  exact (h1 z (sr hz)).congr_of_eventuallyEq hev

theorem tame_add {f g : E → F} {y : E} (hf : TameAt f y) (hg : TameAt g y) :
    TameAt (fun z => f z + g z) y := by
  obtain ⟨r1, hr1, f', K1, hK1, h1, h2⟩ := hf
  obtain ⟨r2, hr2, g', K2, hK2, k1, k2⟩ := hg
  have s1 : Metric.ball y (min r1 r2) ⊆ Metric.ball y r1 := Metric.ball_subset_ball (min_le_left _ _)
  have s2 : Metric.ball y (min r1 r2) ⊆ Metric.ball y r2 := Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨min r1 r2, lt_min hr1 hr2, fun z => f' z + g' z, K1 + K2, by positivity,
    fun z hz => (h1 z (s1 hz)).add (k1 z (s2 hz)), fun z hz w hw => ?_⟩
  have e : f' z + g' z - (f' w + g' w) = (f' z - f' w) + (g' z - g' w) := by abel
  rw [e]
  have a1 := h2 z (s1 hz) w (s1 hw)
  have a2 := k2 z (s2 hz) w (s2 hw)
  calc _ ≤ ‖f' z - f' w‖ + ‖g' z - g' w‖ := norm_add_le _ _
    _ ≤ K1 * ‖z - w‖ + K2 * ‖z - w‖ := add_le_add a1 a2
    _ = (K1 + K2) * ‖z - w‖ := by ring

theorem tame_clm {f : E → F} {y : E} (L : F →L[ℝ] G) (hf : TameAt f y) :
    TameAt (fun z => L (f z)) y := by
  obtain ⟨r, hr, f', K, hK0, h1, h2⟩ := hf
  refine ⟨r, hr, fun z => L.comp (f' z), ‖L‖ * K, by positivity,
    fun z hz => L.hasFDerivAt.comp z (h1 z hz), fun z hz w hw => ?_⟩
  rw [← ContinuousLinearMap.comp_sub]
  calc _ ≤ ‖L‖ * ‖f' z - f' w‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L‖ * (K * ‖z - w‖) := mul_le_mul_of_nonneg_left (h2 z hz w hw) (norm_nonneg _)
    _ = ‖L‖ * K * ‖z - w‖ := by ring

theorem tame_comp {Φ : E → F} {g : F → G} {y : E} (hg : TameAt g (Φ y)) (hΦ : TameAt Φ y) :
    TameAt (fun z => g (Φ z)) y := by
  obtain ⟨r1, hr1, g', K1, hK1, hg1, hg2⟩ := hg
  obtain ⟨r2, hr2, Φ', K2, hK2, hΦ1, hΦ2⟩ := hΦ
  obtain ⟨M1, hStrain, hb1, -, -⟩ := exists_bound_of_lipschitz_fderiv_ball hr1 hK1 hg1 hg2
  obtain ⟨M2, hM2, hb2, hl2, -⟩ := exists_bound_of_lipschitz_fderiv_ball hr2 hK2 hΦ1 hΦ2
  have hq : 0 < r1 / (M2 + 1) := div_pos hr1 (by linarith)
  have s2 : Metric.ball y (min r2 (r1 / (M2 + 1))) ⊆ Metric.ball y r2 := Metric.ball_subset_ball (min_le_left _ _)
  have hmap : ∀ z ∈ Metric.ball y (min r2 (r1 / (M2 + 1))), Φ z ∈ Metric.ball (Φ y) r1 := by
    intro z hz
    have h := hl2 z (s2 hz) y (Metric.mem_ball_self hr2)
    have hzr : ‖z - y‖ < r1 / (M2 + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact lt_of_lt_of_le hz (min_le_right _ _)
    have h3 : ‖z - y‖ * (M2 + 1) < r1 := (lt_div_iff₀ (by linarith)).1 hzr
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (z - y)]
  refine ⟨min r2 (r1 / (M2 + 1)), lt_min hr2 hq, fun z => (g' (Φ z)).comp (Φ' z), K1 * M2 * M2 + M1 * K2,
    by positivity, fun z hz => (hg1 (Φ z) (hmap z hz)).comp z (hΦ1 z (s2 hz)), fun z hz w hw => ?_⟩
  have e : (g' (Φ z)).comp (Φ' z) - (g' (Φ w)).comp (Φ' w) =
      (g' (Φ z) - g' (Φ w)).comp (Φ' z) + (g' (Φ w)).comp (Φ' z - Φ' w) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [e]
  have a1 := hg2 (Φ z) (hmap z hz) (Φ w) (hmap w hw)
  have a2 := hl2 z (s2 hz) w (s2 hw)
  have a3 := hb2 z (s2 hz)
  have a4 := hb1 (Φ w) (hmap w hw)
  have a5 := hΦ2 z (s2 hz) w (s2 hw)
  calc _ ≤ ‖g' (Φ z) - g' (Φ w)‖ * ‖Φ' z‖ + ‖g' (Φ w)‖ * ‖Φ' z - Φ' w‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ (K1 * (M2 * ‖z - w‖)) * M2 + M1 * (K2 * ‖z - w‖) := by
        refine add_le_add (mul_le_mul (a1.trans (mul_le_mul_of_nonneg_left a2 hK1)) a3 (norm_nonneg _)
          (by positivity)) (mul_le_mul a4 a5 (norm_nonneg _) hStrain)
    _ = (K1 * M2 * M2 + M1 * K2) * ‖z - w‖ := by ring

theorem tame_mul {c d : E → ℂ} {y : E} (hc : TameAt c y) (hd : TameAt d y) :
    TameAt (fun z => c z * d z) y := by
  obtain ⟨r1, hr1, c', K1, hK1, hc1, hc2⟩ := hc
  obtain ⟨r2, hr2, d', K2, hK2, hd1, hd2⟩ := hd
  obtain ⟨M1, hStrain, hb1, hl1, hv1⟩ := exists_bound_of_lipschitz_fderiv_ball hr1 hK1 hc1 hc2
  obtain ⟨M2, hM2, hb2, hl2, hv2⟩ := exists_bound_of_lipschitz_fderiv_ball hr2 hK2 hd1 hd2
  have s1 : Metric.ball y (min r1 r2) ⊆ Metric.ball y r1 := Metric.ball_subset_ball (min_le_left _ _)
  have s2 : Metric.ball y (min r1 r2) ⊆ Metric.ball y r2 := Metric.ball_subset_ball (min_le_right _ _)
  have hA1 : 0 ≤ ‖c y‖ + M1 * r1 := by positivity
  have hA2 : 0 ≤ ‖d y‖ + M2 * r2 := by positivity
  refine ⟨min r1 r2, lt_min hr1 hr2, fun z => c z • d' z + d z • c' z,
    (‖c y‖ + M1 * r1) * K2 + M1 * M2 + (‖d y‖ + M2 * r2) * K1 + M2 * M1, by positivity,
    fun z hz => (hc1 z (s1 hz)).mul (hd1 z (s2 hz)), fun z hz w hw => ?_⟩
  have e : (c z • d' z + d z • c' z) - (c w • d' w + d w • c' w) =
      (c z • (d' z - d' w) + (c z - c w) • d' w) + (d z • (c' z - c' w) + (d z - d w) • c' w) := by
    simp only [smul_sub, sub_smul]
    abel
  rw [e]
  have t1 : ‖c z • (d' z - d' w)‖ ≤ (‖c y‖ + M1 * r1) * (K2 * ‖z - w‖) :=
    (norm_smul_le _ _).trans (mul_le_mul (hv1 z (s1 hz)) (hd2 z (s2 hz) w (s2 hw)) (norm_nonneg _) hA1)
  have t2 : ‖(c z - c w) • d' w‖ ≤ (M1 * ‖z - w‖) * M2 :=
    (norm_smul_le _ _).trans (mul_le_mul (hl1 z (s1 hz) w (s1 hw)) (hb2 w (s2 hw)) (norm_nonneg _)
      (by positivity))
  have t3 : ‖d z • (c' z - c' w)‖ ≤ (‖d y‖ + M2 * r2) * (K1 * ‖z - w‖) :=
    (norm_smul_le _ _).trans (mul_le_mul (hv2 z (s2 hz)) (hc2 z (s1 hz) w (s1 hw)) (norm_nonneg _) hA2)
  have t4 : ‖(d z - d w) • c' w‖ ≤ (M2 * ‖z - w‖) * M1 :=
    (norm_smul_le _ _).trans (mul_le_mul (hl2 z (s2 hz) w (s2 hw)) (hb1 w (s1 hw)) (norm_nonneg _)
      (by positivity))
  calc _ ≤ (‖c z • (d' z - d' w)‖ + ‖(c z - c w) • d' w‖) + (‖d z • (c' z - c' w)‖ + ‖(d z - d w) • c' w‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ ((‖c y‖ + M1 * r1) * (K2 * ‖z - w‖) + (M1 * ‖z - w‖) * M2) +
        ((‖d y‖ + M2 * r2) * (K1 * ‖z - w‖) + (M2 * ‖z - w‖) * M1) :=
        add_le_add (add_le_add t1 t2) (add_le_add t3 t4)
    _ = _ := by ring

theorem tame_neg {f : E → F} {y : E} (hf : TameAt f y) : TameAt (fun z => -f z) y :=
  tame_congr (tame_clm (-(ContinuousLinearMap.id ℝ F)) hf) (Filter.Eventually.of_forall fun z => by simp)

theorem tame_sub {f g : E → F} {y : E} (hf : TameAt f y) (hg : TameAt g y) :
    TameAt (fun z => f z - g z) y :=
  tame_congr (tame_add hf (tame_neg hg)) (Filter.Eventually.of_forall fun z => by simp [sub_eq_add_neg])

/-- If `TameAt f y`, then `f` is differentiable on a neighbourhood `U` of `y` and `fderiv ℝ f` is
Lipschitz on `U`. -/
theorem tame_region {f : E → F} {y : E} (h : TameAt f y) :
    ∃ U ∈ nhds y, (∀ q ∈ U, DifferentiableAt ℝ f q) ∧ ∃ K : NNReal, LipschitzOnWith K (fderiv ℝ f) U := by
  obtain ⟨r, hr, f', K, hK0, h1, h2⟩ := h
  refine ⟨Metric.ball y r, Metric.ball_mem_nhds y hr, fun z hz => (h1 z hz).differentiableAt, ⟨K, hK0⟩,
    LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_⟩
  rw [(h1 z hz).fderiv, (h1 w hw).fderiv, dist_eq_norm, dist_eq_norm]
  exact h2 z hz w hw

theorem tame_pi {f : E → (Fin 3 → ℂ)} {y : E} (h : ∀ i, TameAt (fun z => f z i) y) : TameAt f y := by
  have e : ∀ z, f z = ∑ i : Fin 3, ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) i (f z i) := by
    intro z
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h3 := tame_add (tame_add (tame_clm (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 0) (h 0))
    (tame_clm (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 1) (h 1)))
    (tame_clm (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 2) (h 2))
  refine tame_congr h3 (Filter.Eventually.of_forall fun z => ?_)
  rw [e z, Fin.sum_univ_three]

end Tame

end TypeTwoNear

end Internal

end GivenShape

end CertCell

end Breakdown
