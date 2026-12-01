/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDensityModesMirror

/-!
# The weak derivatives of a symmetric field commute with the reflection `z ↦ -z`

## Motivation

A field of second order commutes with the reflection `z ↦ -z` almost everywhere. The mirror
symmetry of the density of the form needs the corresponding rule for the weak gradient and for
the weak second derivative. This module proves it. It serves the analogue with fractional
dissipation (question `unforced`).

## The idea

Let `f` have the weak derivative `g` in the direction `e_j`, with `g` square integrable, and
suppose that `f(mirror y) = c · mirror f(y)` almost everywhere. A test function composed with
the reflection is a test function, and its derivative in the direction `e_j` is `sgn j` times
the derivative of the original at the mirror point. The reflection keeps the measure. So
`y ↦ c · sgn j · mirror g(mirror y)` is also a weak derivative of `f` in the direction `e_j`,
and by uniqueness `g(mirror y) = c · sgn j · mirror g(y)` almost everywhere. Applied to `v` with
`c = 1` this gives the columns of `G`, and applied to the columns of `G` it gives `H`. A linear
or bilinear map with these values on the basis is the conjugate by the reflection.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.gradientMirror`: `GradientMirrorStatement` holds: for
  every field of second order, at almost every `y`,
  `G (mirror y) u = mirror (G y (mirror u))` for all `u`, and
  `H (mirror y) u u' = mirror (H y (mirror u) (mirror u'))` for all `u`, `u'`.
* **general lemma** `Breakdown.FracInternal.CellDensityModesWeak.weak_mirror`: if `g` in `L²` is the
  weak derivative of `f` in the direction `e_j` and `f (mirror y) = c • mirror (f y)` almost
  everywhere, then `g (mirror y) = (c · sgn j) • mirror (g y)` almost everywhere.
* **general lemma** `Breakdown.FracInternal.CellDensityModesWeak.test_comp`,
  `Breakdown.FracInternal.CellDensityModesWeak.deriv_comp`: a test function composed with the
  reflection is a test function, and its derivative in the direction `e_j` at `w` is `sgn j`
  times the derivative of the original at `mirror w`.
* **general lemma** `Breakdown.FracInternal.CellDensityModesWeak.lin_from_units`,
  `Breakdown.FracInternal.CellDensityModesWeak.bilin_from_units`: a linear map `A` with
  `A e_j = sgn j • mirror (B e_j)` satisfies `A u = mirror (B (mirror u))`; the same for
  bilinear maps.
* **general lemma** `Breakdown.FracInternal.CellDensityModesWeak.memLp_col`, `Breakdown.memLp_col2`
  (in `NavierStokes.Unforced.Space.Coord`): the columns `G e_j` and `H e_j e_i` of measurable fields
  with integrable squares are square integrable.

The other 4 public declarations are steps: the reflection of `-u`, the reflection as a
measurable embedding, and the expansion of a vector in the basis.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.GradientMirrorStatement` is in
`NavierStokes.Unforced.FracCell.CellDensityModesMirror`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellDensityModes`,
`NavierStokes.Unforced.FracCell.LayoutRowValueVolume`,
`NavierStokes.Unforced.FracCell.RadialAxisCross` and
`NavierStokes.Unforced.FracCell.RowModeUnfolded`. The module is imported by
`NavierStokes.Unforced.FracCell.CellDensityModesBound` and
`NavierStokes.Unforced.FracCell.CellDensityModesTurn`.

The module uses the shared lemmas `Breakdown.SteadyCert.LinearSolveCore.mirror_coe` of
`NavierStokes.Unforced.FracCert.LinearSolveCore`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace Breakdown.FracInternal.CellDensityModesWeak

open SteadyCert CellCert CellCert.CellAnalysis FracInternal.CellDensityModesMirror

theorem mirror_coe' : (⇑LinearSolveCore.mirrorIsometry.toLinearIsometry : Space → Space) = mirror := rfl

theorem mirror_neg (u : Space) : mirror (-u) = -mirror u := by
  ext i; simp [mirror_apply]

theorem test_comp {φ : Space → ℝ} (hφ : IsTestScalar φ) : IsTestScalar (fun y => φ (mirror y)) := by
  refine ⟨?_, ?_⟩
  · have : (fun y => φ (mirror y)) = φ ∘ (LinearSolveCore.mirrorIsometry.toContinuousLinearEquiv : Space →L[ℝ] Space) := rfl
    rw [this]
    exact hφ.1.comp (ContinuousLinearMap.contDiff _)
  · exact hφ.2.comp_homeomorph LinearSolveCore.mirrorIsometry.toHomeomorph

theorem deriv_comp {φ : Space → ℝ} (hφ : IsTestScalar φ) (w : Space) (j : Fin 3) :
    fderiv ℝ (fun y => φ (mirror y)) w (unitVector j) = sgn j * fderiv ℝ φ (mirror w) (unitVector j) := by
  have hL : (fun y => φ (mirror y)) = φ ∘ (LinearSolveCore.mirrorIsometry.toContinuousLinearEquiv : Space →L[ℝ] Space) := rfl
  rw [hL, fderiv_comp w ((hφ.1.differentiable (by simp)) _)
    (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  have h1 : (LinearSolveCore.mirrorIsometry.toContinuousLinearEquiv : Space →L[ℝ] Space) (unitVector j)
      = sgn j • unitVector j := mirror_unit j
  have h2 : (LinearSolveCore.mirrorIsometry.toContinuousLinearEquiv : Space →L[ℝ] Space) w = mirror w := rfl
  rw [h1, h2, map_smul, smul_eq_mul]

theorem weak_mirror {f g : Space → Space} (j : Fin 3) (c : ℝ)
    (hw : ∀ φ : Space → ℝ, IsTestScalar φ → ∫ y, fderiv ℝ φ y (unitVector j) • f y = -∫ y, φ y • g y)
    (hg : MemLp g 2 volume) (hf : ∀ᵐ y ∂volume, f (mirror y) = c • mirror (f y)) :
    ∀ᵐ y ∂volume, g (mirror y) = (c * sgn j) • mirror (g y) := by
  have hmp := LinearSolveCore.mirror_measurePreserving
  have hg1 : LocallyIntegrable (fun y => g (mirror y)) volume :=
    (hg.comp_measurePreserving hmp).locallyIntegrable (by norm_num)
  have hg2 : LocallyIntegrable (fun y => (c * sgn j) • mirror (g y)) volume := by
    have : MemLp (fun y => mirror (g y)) 2 volume := by
      rw [← SteadyCert.LinearSolveCore.mirror_coe]
      exact LinearSolveCore.mirrorIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hg
    exact (this.const_smul (c * sgn j)).locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq hg1 hg2 fun φ hφd hφs => ?_
  have hφ : IsTestScalar φ := ⟨hφd, hφs⟩
  have lhs : (∫ y, φ y • g (mirror y)) = -(sgn j • ∫ y, fderiv ℝ φ y (unitVector j) • f (mirror y)) := by
    have e1 : (∫ y, φ y • g (mirror y)) = ∫ y, φ (mirror y) • g y := by
      rw [← hmp.integral_comp SteadyCert.mirror_emb (fun y => φ (mirror y) • g y)]
      simp only [SteadyCert.mirror_mirror]
    have e2 : (∫ y, fderiv ℝ (fun y => φ (mirror y)) y (unitVector j) • f y)
        = sgn j • ∫ y, fderiv ℝ φ y (unitVector j) • f (mirror y) := by
      simp only [deriv_comp hφ]
      rw [← integral_smul, ← hmp.integral_comp SteadyCert.mirror_emb]
      simp only [SteadyCert.mirror_mirror, smul_smul]
    have h := hw _ (test_comp hφ)
    rw [e2] at h
    rw [e1, h, neg_neg]
  have rhs : (∫ y, φ y • (c * sgn j) • mirror (g y)) = -((c * sgn j) • mirror (∫ y, fderiv ℝ φ y (unitVector j) • f y)) := by
    have : (fun y => φ y • (c * sgn j) • mirror (g y)) = fun y => (c * sgn j) • LinearSolveCore.mirrorIsometry.toLinearIsometry (φ y • g y) := by
      funext y; rw [map_smul, smul_comm]; rfl
    rw [this, integral_smul, LinearIsometry.integral_comp_comm, mirror_coe', hw φ hφ, mirror_neg, smul_neg, neg_neg]
  rw [lhs, rhs]
  have e3 : (∫ y, fderiv ℝ φ y (unitVector j) • f (mirror y)) = c • mirror (∫ y, fderiv ℝ φ y (unitVector j) • f y) := by
    rw [integral_congr_ae (hf.mono fun y hy => by rw [hy])]
    have : (fun y => fderiv ℝ φ y (unitVector j) • c • mirror (f y))
        = fun y => c • LinearSolveCore.mirrorIsometry.toLinearIsometry (fderiv ℝ φ y (unitVector j) • f y) := by
      funext y; rw [map_smul, smul_comm]; rfl
    rw [this, integral_smul, LinearIsometry.integral_comp_comm, mirror_coe']
  rw [e3, smul_smul, mul_comm (sgn j) c]


theorem lin_from_units {A B : Space →L[ℝ] Space}
    (h : ∀ j, A (unitVector j) = sgn j • mirror (B (unitVector j))) (u : Space) :
    A u = mirror (B (mirror u)) := by
  conv_lhs => rw [vec_expand u]
  conv_rhs => rw [vec_expand (mirror u)]
  simp only [map_sum, map_smul, h]
  simp only [Fin.sum_univ_three]
  ext a
  simp only [mirror_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem bilin_from_units {A B : Space →L[ℝ] Space →L[ℝ] Space}
    (h : ∀ j i, A (unitVector j) (unitVector i) = (sgn i * sgn j) • mirror (B (unitVector j) (unitVector i)))
    (u u' : Space) : A u u' = mirror (B (mirror u) (mirror u')) := by
  conv_lhs => rw [vec_expand u, vec_expand u']
  conv_rhs => rw [vec_expand (mirror u), vec_expand (mirror u')]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, h]
  simp only [Fin.sum_univ_three]
  ext a
  simp only [mirror_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem memLp_col {G : Space → (Space →L[ℝ] Space)} (hm : AEStronglyMeasurable G volume)
    (hi : Integrable (fun y => entrySq (G y))) (j : Fin 3) : MemLp (fun y => G y (unitVector j)) 2 volume := by
  have hmj : AEStronglyMeasurable (fun y => G y (unitVector j)) volume :=
    hm.apply_continuousLinearMap (unitVector j)
  refine (memLp_two_iff_integrable_sq_norm hmj).2 (hi.mono' (hmj.norm.pow 2) (Filter.Eventually.of_forall fun y => ?_))
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  unfold entrySq
  exact Finset.single_le_sum (f := fun i => ‖G y (unitVector i)‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)


end Breakdown.FracInternal.CellDensityModesWeak

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert FracInternal.CellDensityModesMirror FracInternal.CellDensityModesWeak

theorem gradientMirror : GradientMirrorStatement := by
  intro m v G H hs
  have hv : ∀ᵐ y ∂volume, v (mirror y) = (1 : ℝ) • mirror (v y) :=
    hs.symmetric.2.mono fun y hy => by rw [hy, one_smul]
  have hG : ∀ j, ∀ᵐ y ∂volume, G (mirror y) (unitVector j) = (1 * sgn j) • mirror (G y (unitVector j)) :=
    fun j => weak_mirror (f := v) (g := fun y => G y (unitVector j)) j 1
      (fun φ hφ => hs.weak_gradient φ hφ j) (Breakdown.FracInternal.CellDensityModesWeak.memLp_col hs.measurable_gradient hs.gradient_two j) hv
  have hH : ∀ i j, ∀ᵐ y ∂volume, H (mirror y) (unitVector j) (unitVector i)
      = (sgn i * sgn j) • mirror (H y (unitVector j) (unitVector i)) := fun i j =>
    weak_mirror (f := fun y => G y (unitVector i)) (g := fun y => H y (unitVector j) (unitVector i)) j (sgn i)
      (fun φ hφ => hs.weak_second φ hφ i j) (memLp_col2 hs.measurable_second hs.second_two j i)
      ((hG i).mono fun y hy => by rw [hy, one_mul])
  filter_upwards [ae_all_iff.2 hG, ae_all_iff.2 (fun i => ae_all_iff.2 (hH i))] with y hGy hHy
  exact ⟨lin_from_units (fun j => by rw [hGy j, one_mul]), bilin_from_units (fun j i => hHy i j)⟩

end Breakdown.CellCert.CellAnalysis
