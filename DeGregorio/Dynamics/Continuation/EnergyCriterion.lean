/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.Segment
public import DeGregorio.Stability.Bootstrap.H1Bound

/-!
# Bounded paper energy excludes finite maximal H² trajectories

The energy-to-H¹ estimate applies to the C¹, compact, odd slices of a
normalized trajectory, and the resulting fixed bound feeds terminal extension.
The stability inputs are membership in the paper energy domain and a uniform
bound on the paper energy.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open DeGregorio DeGregorio.Stability

namespace DeGregorio.NormalizedH2Segment

open Profiles

local notation "f₀" => interpolatedProfile exactSlopes

/-- Uniform finite paper energy extends a locally H² normalized
segment. The ordinary H¹ continuation bound is derived from the energy. -/
theorem exists_extension_of_weighted_energy {w₀ : ℝ → ℝ} (a : NormalizedH2Segment w₀)
    {E : ℝ} (hE : 0 ≤ E)
    (henergy : ∀ t ∈ Ioo 0 a.duration,
      WeightedEnergyIntegrable originCutoff rightCutoff f₀
        (fun x ↦ a.fields.vorticity x t - f₀ x))
    (hbound : ∀ t ∈ Ioo 0 a.duration,
      weightedEnergySquared originCutoff rightCutoff f₀
        (fun x ↦ a.fields.vorticity x t - f₀ x) ≤ E ^ 2) :
    ∃ b : NormalizedH2Segment w₀, a ≤ b ∧ a.duration < b.duration := by
  apply a.exists_extension
    (M := lpNorm f₀ 2 volume + lpNorm (deriv f₀) 2 volume + 109 * E)
  intro t ht
  have hcc := Ioo_subset_Ico_self ht
  have hg := a.trajectory.spatial_vorticity hcc
  have hs := a.trajectory.support hcc
  have hzero : ∀ x, 10 ≤ x → a.fields.vorticity x t = 0 := by
    have hopen : Function.support (fun x ↦ a.fields.vorticity x t) ⊆ Ioo (-10) 10 := by
      rw [← interior_Icc]
      exact hg.continuous.isOpen_support.subset_interior_iff.mpr (subset_closure.trans hs)
    intro x hx
    exact Function.notMem_support.mp fun hn ↦ (hopen hn).2.not_ge hx
  exact lpNorm_add_lpNorm_deriv_le_of_weightedEnergySquared_le hg
    (a.trajectory.odd hcc).1 hzero hE (henergy t ht) (hbound t ht)

end DeGregorio.NormalizedH2Segment
