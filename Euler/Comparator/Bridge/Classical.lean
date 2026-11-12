/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Core.Geometry.EuclideanNotation
import Euler.Comparator.Definitions
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Classical regularity of Comparator solutions

A global solution in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3` of
`Euler.Comparator.Definitions` is jointly smooth on `ℝ³ × [0,∞)` and has finite energy at every
time. So each slice at a time `t ≥ 0` is smooth in space and square integrable. At `t > 0` the
one-sided time derivative of the class is the ordinary one, and the Euler equation holds
pointwise. These facts start the exclusion of global solutions in `Euler.euler_breakdown_R3`,
which compares such a solution with the maximal solution of Theorem 1.1: the vorticity equation of
`Euler.Vorticity.Transport.Scalar`, the weak pairings of
`Euler.Analysis.Energy.Projected.EulerPairing` and the recovery of
`Euler.Comparator.Recovery.LocalEvolution` are built on them.

## Main results

* `Euler.EulerExistenceAndSmoothnessR3.velocity_contDiff`,
  `Euler.EulerExistenceAndSmoothnessR3.pressure_contDiff`: the slices at times `t ≥ 0` are smooth
* `Euler.EulerExistenceAndSmoothnessR3.velocity_memLp`: the velocity slices are square integrable
* `Euler.EulerExistenceAndSmoothnessR3.pointwise_euler`: the Euler equation as an ordinary time
  derivative at times `t > 0`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3

open scoped Core

variable {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- Each velocity slice at a nonnegative time is smooth in space. -/
theorem velocity_contDiff (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (v · t) := by
  exact h.velocity_smooth.comp_contDiff (contDiff_id.prodMk contDiff_const)
    (fun x ↦ ⟨mem_univ x, ht⟩)

/-- Each pressure slice at a nonnegative time is smooth in space. -/
theorem pressure_contDiff (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (p · t) := by
  exact h.pressure_smooth.comp_contDiff (contDiff_id.prodMk contDiff_const)
    (fun x ↦ ⟨mem_univ x, ht⟩)

/-- Each velocity slice at a nonnegative time is square integrable as a vector field. -/
theorem velocity_memLp (t : ℝ) (ht : 0 ≤ t) : MemLp (v · t) 2 volume := by
  exact (memLp_norm_iff (h.velocity_contDiff t ht).continuous.aestronglyMeasurable).mp
    (h.integrable t ht)

/-- At positive times the Euler equation holds as an ordinary time derivative at each point,
since the one-sided derivative within `[0,∞)` agrees with the two-sided one there. -/
theorem pointwise_euler (x : ℝ³) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (v x ·)
      (-fderiv ℝ (v · t) x (v x t) - gradient (p · t) x) t := by
  have hs : ContDiffOn ℝ ∞ (v x ·) (Ici 0) :=
    h.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun r hr ↦ ⟨mem_univ x, hr⟩)
  have hd : DifferentiableAt ℝ (v x ·) t :=
    (hs.differentiableOn (by simp) t ht.le).differentiableAt (Ici_mem_nhds ht)
  have he := h.euler x t ht.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at he
  have he' : deriv (v x ·) t =
      -fderiv ℝ (v · t) x (v x t) - gradient (p · t) x := by
    simpa only [sub_eq_add_neg, add_comm] using eq_sub_of_add_eq he
  rw [← he']
  exact hd.hasDerivAt

end Euler.EulerExistenceAndSmoothnessR3
