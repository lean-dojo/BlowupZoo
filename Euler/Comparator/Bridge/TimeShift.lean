/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Core.Geometry.EuclideanNotation
import Euler.Comparator.Bridge.Classical
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Time translation of Comparator solutions

Restarting a global solution of `Euler.EulerExistenceAndSmoothnessR3` at a time `a ≥ 0` gives a
global solution whose initial datum is the slice at `a`. The one-sided equation at the new initial
time and the uniform energy bound carry over. `Euler.Comparator.Maximal.EvolutionIdentification`
uses this to apply the local recovery of `Euler.Comparator.Recovery.LocalEvolution` at every time
where the vorticity is compactly supported, not only at time zero.

## Main results

* `Euler.EulerExistenceAndSmoothnessR3.shiftTime`: restarting at a time `a ≥ 0`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section


open Set MeasureTheory
open scoped ContDiff

namespace Euler.EulerExistenceAndSmoothnessR3

open scoped Core

variable {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}

/-- Restarting a global solution at a nonnegative time `a` gives a global solution whose
initial datum is the slice at `a`. -/
theorem shiftTime (h : EulerExistenceAndSmoothnessR3 u₀ v p)
    (a : ℝ) (ha : 0 ≤ a) :
    EulerExistenceAndSmoothnessR3 (v · a)
      (fun x t ↦ v x (a + t)) (fun x t ↦ p x (a + t)) := by
  have hv (x : ℝ³) : ContDiffOn ℝ ∞ (v x ·) (Ici 0) :=
    h.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun r hr ↦ ⟨mem_univ x, hr⟩)
  refine {
    euler := ?_
    div_free := fun x t ht ↦ h.div_free x (a + t) (add_nonneg ha ht)
    initial_condition := fun x ↦ by simp
    velocity_smooth := ?_
    pressure_smooth := ?_
    integrable := fun t ht ↦ h.integrable (a + t) (add_nonneg ha ht)
    globally_bounded_energy := ?_ }
  · intro x t ht
    have hd := ((hv x).differentiableOn (by simp) (a + t)
      (add_nonneg ha ht)).hasDerivWithinAt
    have hi : HasDerivWithinAt (fun r : ℝ ↦ a + r) 1 (Ici 0) t := by
      simpa only [zero_add, id_eq] using ((hasDerivAt_id t).const_add a).hasDerivWithinAt
    have hc := hd.scomp t hi (fun r hr ↦ add_nonneg ha hr)
    have he : derivWithin (fun r ↦ v x (a + r)) (Ici 0) t =
        derivWithin (v x ·) (Ici 0) (a + t) := by
      simpa only [Function.comp_def, one_smul] using
        hc.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [he]
    exact h.euler x (a + t) (add_nonneg ha ht)
  · exact h.velocity_smooth.comp
      (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn
      (fun z hz ↦ ⟨mem_univ z.1, add_nonneg ha hz.2⟩)
  · exact h.pressure_smooth.comp
      (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn
      (fun z hz ↦ ⟨mem_univ z.1, add_nonneg ha hz.2⟩)
  · obtain ⟨E, hE⟩ := h.globally_bounded_energy
    exact ⟨E, fun t ht ↦ hE (a + t) (add_nonneg ha ht)⟩

end Euler.EulerExistenceAndSmoothnessR3
