/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Bridge.Classical
import Euler.Analysis.Curl.TimeDerivative
import Euler.Analysis.Curl.TransportAlgebra
import Euler.Vorticity.Transport.Equation

/-!
# The vorticity equation from the Euler equation

For a solution `v` in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3`, the curl of the
pointwise Euler equation of `Euler.Comparator.Bridge.Classical` gives the vorticity equation
`∂ₜω = (ω·∇)v − (v·∇)ω` for `ω = curl v` and `t > 0`. Along the material direction `(1, v)` the
derivative of `ω` is the stretching term `(ω·∇)v`. The velocity, its spatial derivative and the
vorticity are jointly continuous up to `t = 0`. The transport lemma of
`Euler.Vorticity.Transport.Equation` then keeps `ω` zero along every particle path that starts
where the initial vorticity vanishes. `Euler.Vorticity.Transport.Reversed` and
`Euler.Comparator.Recovery.CompactVorticity` use this to confine the vorticity, and
`Euler.Comparator.Recovery.SpatialJets` uses the joint smoothness up to `t = 0`.

## Main results

* `Euler.EulerExistenceAndSmoothnessR3.vorticity_hasDerivAt`: the vorticity equation for `t > 0`
* `Euler.EulerExistenceAndSmoothnessR3.vorticity_material_derivative`: the material derivative of
  the vorticity is `(ω·∇)v`
* `Euler.EulerExistenceAndSmoothnessR3.velocity_joint_contDiffOn`: joint smoothness on
  `[0, ∞) × ℝ³`, in time-first coordinates
* `Euler.EulerExistenceAndSmoothnessR3.vorticity_continuousOn`
* `Euler.EulerExistenceAndSmoothnessR3.vorticity_eq_zero_along_trajectory`: zero vorticity stays
  zero along a particle path on a compact time interval

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section

open Set InnerProductSpace EulerSmoothLimit EulerMeanCutoffCurl
open scoped ContDiff Topology Gradient

namespace Euler.EulerExistenceAndSmoothnessR3

variable {u₀ : ℝ^3 → ℝ^3} {v : ℝ^3 → ℝ → ℝ^3} {p : ℝ^3 → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- The reference's joint smoothness in time-first coordinates. -/
private theorem velocity_joint_contDiffAt (t : ℝ) (ht : 0 < t) (x : ℝ^3) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ^3 ↦ v z.2 z.1) (t, x) := by
  have hc : ContDiffAt ℝ ∞ (Function.uncurry v) (x, t) :=
    h.velocity_smooth.contDiffAt (prod_mem_nhds Filter.univ_mem (Ici_mem_nhds ht))
  exact hc.comp (t, x) (contDiffAt_snd.prodMk contDiffAt_fst)

/-- The time derivative of vorticity, obtained by taking curl of the
scalar-pressure Euler equation and commuting the ordinary derivatives. -/
private theorem vorticity_hasDerivAt (t : ℝ) (ht : 0 < t) (x : ℝ^3) :
    HasDerivAt (fun r ↦ vectorCurl (v · r) x)
      (fderiv ℝ (v · t) x (vectorCurl (v · t) x) -
        fderiv ℝ (vectorCurl (v · t)) x (v x t)) t := by
  have hc := ComparatorBridge.vectorCurl_hasDerivAt
    ((h.velocity_joint_contDiffAt t ht x).of_le (by simp))
  have heq : (fun y ↦ deriv (v y ·) t) =
      (fun y ↦ -fderiv ℝ (v · t) y (v y t) - ∇ (p · t) y) := by
    funext y
    exact (h.pointwise_euler y t ht).deriv
  have hdiv : EulerSmoothLimit.divergence (v · t) x = 0 := h.div_free x t ht.le
  rw [heq, Euler.ComparatorCurlTransport.vectorCurl_euler_rhs (v · t) (p · t)
    (h.velocity_contDiff t ht.le) (h.pressure_contDiff t ht.le) x hdiv] at hc
  exact hc

/-- The full spacetime derivative of ordinary curl satisfies the vorticity
stretching law in the material direction `(1,v)`. -/
private theorem vorticity_material_derivative (t : ℝ) (ht : 0 < t) (x : ℝ^3) :
    fderiv ℝ (fun z : ℝ × ℝ^3 ↦ vectorCurl (v · z.1) z.2)
      (t, x) (1, v x t) = fderiv ℝ (v · t) x (vectorCurl (v · t) x) := by
  rw [ComparatorBridge.joint_vectorCurl_fderiv_apply
    (h.velocity_joint_contDiffAt t ht x)]
  have hcurl : vectorCurl (fun y ↦ deriv (v y ·) t) x =
      fderiv ℝ (v · t) x (vectorCurl (v · t) x) -
        fderiv ℝ (vectorCurl (v · t)) x (v x t) := by
    exact (ComparatorBridge.vectorCurl_hasDerivAt
      ((h.velocity_joint_contDiffAt t ht x).of_le (by simp))).unique
      (h.vorticity_hasDerivAt t ht x)
  rw [hcurl]
  abel


/-- Joint smoothness in time-first coordinates, including the initial time. -/
theorem velocity_joint_contDiffOn :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^3 ↦ v z.2 z.1)
      (Ici 0 ×ˢ (univ : Set ℝ^3)) :=
  h.velocity_smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun _z hz ↦ ⟨mem_univ _, hz.1⟩)

/-- Ordinary spatial derivatives remain jointly continuous at time zero. -/
private theorem velocity_spatial_fderiv_continuousOn :
    ContinuousOn (fun z : ℝ × ℝ^3 ↦ fderiv ℝ (v · z.1) z.2)
      (Ici 0 ×ˢ (univ : Set ℝ^3)) :=
  (h.velocity_joint_contDiffOn.fderiv_snd isOpen_univ (k := 0) (by simp)).continuousOn

/-- Vorticity is jointly continuous through the initial time. -/
private theorem vorticity_continuousOn :
    ContinuousOn (fun z : ℝ × ℝ^3 ↦ vectorCurl (v · z.1) z.2)
      (Ici 0 ×ˢ (univ : Set ℝ^3)) :=
  (ComparatorBridge.joint_vectorCurl_contDiffOn h.velocity_joint_contDiffOn).continuousOn

/-- Zero vorticity is preserved on any particle trajectory that
exists on the whole compact time interval. -/
theorem vorticity_eq_zero_along_trajectory
    (X : ℝ → ℝ^3) (T : ℝ) (hX : ContinuousOn X (Icc 0 T))
    (hXd : ∀ r ∈ Ioo 0 T, HasDerivAt X (v (X r) r) r)
    (hz : vectorCurl (v · 0) (X 0) = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    vectorCurl (v · t) (X t) = 0 := by
  apply ComparatorBridge.transport_eq_zero_along_trajectory
    (fun z : ℝ × ℝ^3 ↦ vectorCurl (v · z.1) z.2)
    (fun z : ℝ × ℝ^3 ↦ v z.2 z.1) X T
  · exact h.vorticity_continuousOn.mono
      (by intro z hz; exact ⟨hz.1.1, hz.2⟩)
  · exact hX
  · exact h.velocity_spatial_fderiv_continuousOn.comp (continuousOn_id.prodMk hX)
      (fun r hr ↦ ⟨hr.1, mem_univ _⟩)
  · intro r hr
    exact (ComparatorBridge.joint_vectorCurl_contDiffAt
      (h.velocity_joint_contDiffAt r hr.1 (X r))).differentiableAt (by simp)
  · intro r hr
    exact h.vorticity_material_derivative r hr.1 (X r)
  · exact hXd
  · exact hz
  · exact ht


end Euler.EulerExistenceAndSmoothnessR3
