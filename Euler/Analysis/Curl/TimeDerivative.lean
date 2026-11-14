/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import Euler.Mean.Boundary.Operator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# Time derivatives of the curl

For a velocity `u(t, x)` that is `C²` jointly in time and space, the curl of the time slice is
differentiable in time and its time derivative is the curl of `∂ₜ u`. The curl is written as the
linear map `curlLinear` applied to the spatial derivative, so the mixed derivative
commutation reduces to symmetry of second derivatives. Joint smoothness of `(t, x) ↦ curl u(t)(x)`
follows. These identities give the vorticity equation used in the continuation criterion of §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/
public section

noncomputable section

open Set Filter EulerMeanBoundary EulerMeanCutoffCurl
open Core.SpatialCurl (curlLinear curlLinear_apply)
open scoped ContDiff Topology

namespace Euler.ComparatorBridge

/-- The ordinary derivative of a spatial slice is the spatial restriction of
its joint derivative. -/
private theorem fderiv_spatial_slice {u : ℝ × ℝ^3 → ℝ^3} {t : ℝ} {x : ℝ^3}
    (hu : DifferentiableAt ℝ u (t, x)) :
    fderiv ℝ (fun y ↦ u (t, y)) x =
      (fderiv ℝ u (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ^3) := by
  have h := hu.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [show (fun y ↦ u (t, y)) = u ∘ (fun y ↦ (t, y)) from rfl, h.fderiv]
  congr 1

/-- The ordinary derivative of a time slice is the time direction of the
joint derivative. -/
private theorem deriv_time_slice {u : ℝ × ℝ^3 → ℝ^3} {t : ℝ} {x : ℝ^3}
    (hu : DifferentiableAt ℝ u (t, x)) :
    deriv (fun r ↦ u (r, x)) t = fderiv ℝ u (t, x) (1, 0) := by
  have h := hu.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  simpa only [Function.comp_def, id_eq] using h.deriv

/-- Mixed differentiation commutes using only local joint `C²` regularity. -/
private theorem spatial_fderiv_hasDerivAt {u : ℝ × ℝ^3 → ℝ^3} {t : ℝ} {x : ℝ^3}
    (hu : ContDiffAt ℝ 2 u (t, x)) :
    HasDerivAt (fun r ↦ fderiv ℝ (fun y ↦ u (r, y)) x)
      (fderiv ℝ (fun y ↦ deriv (fun r ↦ u (r, y)) t) x) t := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) (t, x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ u z := by
    filter_upwards [(hu.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by norm_num)]
      with z hz
    exact hz.differentiableAt (by norm_num)
  have htime := hdu.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hmatrix := htime.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ ℝ^3))
  have hspatial := hdu.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hvelocity := hspatial.clm_apply (hasFDerivAt_const (1, (0 : ℝ^3)) x)
  have heq : (fun y ↦ deriv (fun r ↦ u (r, y)) t) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ u (t, y) (1, 0)) := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto x).eventually hnear]
      with y hy
    exact deriv_time_slice hy
  have hvelocity' := hvelocity.congr_of_eventuallyEq heq
  have hderiv : fderiv ℝ (fun y ↦ deriv (fun r ↦ u (r, y)) t) x =
      ((fderiv ℝ (fderiv ℝ u) (t, x)) (1, 0)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℝ^3) := by
    rw [hvelocity'.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simpa using hu.isSymmSndFDerivAt (by norm_num) (0, v) (1, 0)
  rw [hderiv]
  have hmatrix' : HasDerivAt (fun r ↦ (fderiv ℝ u (r, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℝ^3))
      (((fderiv ℝ (fderiv ℝ u) (t, x)) (1, 0)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℝ^3)) t := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_zero, add_zero] using hmatrix
  apply hmatrix'.congr_of_eventuallyEq
  filter_upwards [((continuous_id.prodMk continuous_const).tendsto t).eventually hnear]
    with r hr
  exact fderiv_spatial_slice hr

/-- The derivative in time is differentiable in space under local `C²`
regularity. -/
private theorem time_deriv_differentiableAt {u : ℝ × ℝ^3 → ℝ^3} {t : ℝ} {x : ℝ^3}
    (hu : ContDiffAt ℝ 2 u (t, x)) :
    DifferentiableAt ℝ (fun y ↦ deriv (fun r ↦ u (r, y)) t) x := by
  have hswap : ContDiffAt ℝ 2 (fun z : ℝ^3 × ℝ ↦ u (z.2, z.1)) (x, t) :=
    hu.comp (x, t) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hf : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun r ↦ u (r, y)) t) x :=
    hswap.fderiv contDiffAt_const (by norm_num)
  exact (hf.clm_apply contDiffAt_const).differentiableAt (by norm_num)

/-- Spatial curl commutes with ordinary time differentiation at each point
of local joint `C²` regularity. -/
theorem vectorCurl_hasDerivAt {u : ℝ × ℝ^3 → ℝ^3} {t : ℝ} {x : ℝ^3}
    (hu : ContDiffAt ℝ 2 u (t, x)) :
    HasDerivAt (fun r ↦ vectorCurl (fun y ↦ u (r, y)) x)
      (vectorCurl (fun y ↦ deriv (fun r ↦ u (r, y)) t) x) t := by
  have hc := curlLinear.hasFDerivAt.comp_hasDerivAt t
    (spatial_fderiv_hasDerivAt hu)
  rw [vectorCurl_eq_matrix _ x (time_deriv_differentiableAt hu)]
  apply hc.congr_of_eventuallyEq
  have hnear : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ u z := by
    filter_upwards [(hu.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by norm_num)]
      with z hz
    exact hz.differentiableAt (by norm_num)
  filter_upwards [((continuous_id.prodMk continuous_const).tendsto t).eventually hnear]
    with r hr
  exact (vectorCurl_eq_matrix _ x
    (hr.comp x (differentiableAt_const r |>.prodMk differentiableAt_id)))

/-- Joint spatial curl retains local joint smoothness. -/
theorem joint_vectorCurl_contDiffAt {u : ℝ × ℝ^3 → ℝ^3} {t : ℝ} {x : ℝ^3}
    (hu : ContDiffAt ℝ ∞ u (t, x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ^3 ↦ vectorCurl (fun y ↦ u (z.1, y)) z.2)
      (t, x) := by
  have hd : ContDiffAt ℝ ∞ (fun z ↦ (fderiv ℝ u z).comp
      (ContinuousLinearMap.inr ℝ ℝ ℝ^3)) (t, x) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hc := curlLinear.contDiff.contDiffAt.comp (t, x) hd
  apply hc.congr_of_eventuallyEq
  have hnear : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ u z := by
    filter_upwards [(hu.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by norm_num)]
      with z hz
    exact hz.differentiableAt (by norm_num)
  filter_upwards [hnear] with z hz
  have hspace : DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2 := by fun_prop
  rw [vectorCurl_eq_matrix _ z.2 hspace, fderiv_spatial_slice hz]
  rfl

/-- Joint differentiation along a spacetime direction splits into the curl
of the time derivative and spatial transport of the curl. -/
theorem joint_vectorCurl_fderiv_apply {u : ℝ × ℝ^3 → ℝ^3} {t : ℝ} {x : ℝ^3}
    (hu : ContDiffAt ℝ ∞ u (t, x)) (a : ℝ^3) :
    fderiv ℝ (fun z : ℝ × ℝ^3 ↦ vectorCurl (fun y ↦ u (z.1, y)) z.2)
      (t, x) (1, a) =
      vectorCurl (fun y ↦ deriv (fun r ↦ u (r, y)) t) x +
        fderiv ℝ (vectorCurl (fun y ↦ u (t, y))) x a := by
  let w : ℝ × ℝ^3 → ℝ^3 := fun z ↦ vectorCurl (fun y ↦ u (z.1, y)) z.2
  have hw : DifferentiableAt ℝ w (t, x) :=
    (joint_vectorCurl_contDiffAt hu).differentiableAt (by simp)
  have ht : fderiv ℝ w (t, x) (1, 0) =
      vectorCurl (fun y ↦ deriv (fun r ↦ u (r, y)) t) x :=
    (deriv_time_slice hw).symm.trans
      (vectorCurl_hasDerivAt (hu.of_le (by simp))).deriv
  have hx := congrArg (fun L : ℝ^3 →L[ℝ] ℝ^3 ↦ L a) (fderiv_spatial_slice hw)
  change fderiv ℝ w (t, x) (1, a) = _
  rw [show ((1 : ℝ), a) = (1, (0 : ℝ^3)) + (0, a) by simp, map_add, ht]
  congr 1
  exact hx.symm

/-- Spatial curl preserves joint smoothness on a time set, including its
boundary, because spatial differentiation is always on the full space. -/
theorem joint_vectorCurl_contDiffOn {u : ℝ × ℝ^3 → ℝ^3} {S : Set ℝ}
    (hu : ContDiffOn ℝ ∞ u (S ×ˢ (univ : Set ℝ^3))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^3 ↦ vectorCurl (fun y ↦ u (z.1, y)) z.2)
      (S ×ˢ (univ : Set ℝ^3)) := by
  apply (curlLinear.contDiff.comp_contDiffOn (hu.fderiv_snd isOpen_univ (by simp))).congr
  intro z hz
  exact vectorCurl_eq_matrix _ z.2 ((hu.contDiff_prodMk_right hz.1).differentiable (by simp) z.2)

end Euler.ComparatorBridge
