/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Vorticity.Transport.Scalar
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Vorticity along reverse-time trajectories

Let `v` be a solution in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3` and let `X` be
a path on `[0, T]` with `X'(s) = −v(X(s), T − s)`, so that it follows the particle paths of `v`
backward from time `T` to time `0`. If `curl v(T)` is nonzero at `X(0)`, then the initial
vorticity is nonzero at `X(T)`. This is the time reversal of
`Euler.EulerExistenceAndSmoothnessR3.vorticity_eq_zero_along_trajectory`, which keeps zero
vorticity zero along a particle path. `Euler.Comparator.Recovery.CompactVorticity` applies it to
the backward flows of the truncations of `v`, inside the radius where they equal `v`.

## Main results

* `Euler.EulerExistenceAndSmoothnessR3.vorticity_ne_zero_along_reverse_trajectory`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section

open Set EulerSmoothLimit EulerMeanCutoffCurl
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3

variable {u₀ : ℝ^3 → ℝ^3} {v : ℝ^3 → ℝ → ℝ^3} {p : ℝ^3 → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- A reverse-time particle path carrying nonzero vorticity at time `T`
reaches a point with nonzero initial vorticity. -/
theorem vorticity_ne_zero_along_reverse_trajectory
    (X : ℝ → ℝ^3) (T : ℝ) (hT : 0 ≤ T)
    (hX : ContinuousOn X (Icc 0 T))
    (hXd : ∀ s ∈ Ioo 0 T, HasDerivAt X (-v (X s) (T - s)) s)
    (hne : vectorCurl (v · T) (X 0) ≠ 0) :
    vectorCurl (v · 0) (X T) ≠ 0 := by
  intro hz
  have hY : ContinuousOn (fun r ↦ X (T - r)) (Icc 0 T) :=
    hX.comp (continuousOn_const.sub continuousOn_id)
      (fun r hr ↦ ⟨sub_nonneg.mpr hr.2, sub_le_self T hr.1⟩)
  have hYd : ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ X (T - s)) (v (X (T - r)) r) r := by
    intro r hr
    have hs : T - r ∈ Ioo 0 T := ⟨sub_pos.mpr hr.2, sub_lt_self T hr.1⟩
    simpa only [sub_sub_cancel, neg_neg] using
      HasDerivAt.comp_const_sub T r (hXd (T - r) hs)
  have hi : vectorCurl (v · 0) (X (T - 0)) = 0 := by simpa using hz
  have he := h.vorticity_eq_zero_along_trajectory (fun r ↦ X (T - r)) T
    hY hYd hi T ⟨hT, le_rfl⟩
  apply hne
  simpa only [sub_self] using he

end Euler.EulerExistenceAndSmoothnessR3
