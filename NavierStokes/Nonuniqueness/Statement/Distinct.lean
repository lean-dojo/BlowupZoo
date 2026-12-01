/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Statement.Energy

/-!
# Distinct solutions

The solutions of the library are distinguished by their velocities at time one, `L²` classes. A
Leray–Hopf solution of the library is weakly continuous into `L²` on `[0, 1]`, so two solutions
whose velocities agree almost everywhere on `(0, 1) × ℝ³` have the same velocity at time one
(`velocityL2Slice_one_eq_of_ae_eq`): the slices agree at almost every time of `(0, 1)`, these
times accumulate at `1`, and the weak topology is Hausdorff.
-/

@[expose] public section

open MeasureTheory Set Function Filter IncompressibleFlow PDE.Common
open scoped ENNReal Topology

namespace NavierStokes.Nonuniqueness.Statement

variable {u₀ : ℝ^3 → ℝ^3} {hu₀ : DistributionallyDivergenceFree u₀}

/-- Lebesgue measure on `(0, 1) × ℝ³` is the product of the restricted measures. -/
theorem volume_restrict_Ioo_prod :
    (volume : Measure (ℝ × ℝ^3)).restrict (Ioo 0 1 ×ˢ univ) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod volume := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- Times of full measure in `(0, 1)` accumulate at `1`. -/
theorem one_mem_closure_of_ae {S : Set ℝ} (hS : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ∈ S) :
    (1 : ℝ) ∈ closure (Ioo 0 1 ∩ S) := by
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  set a := max 0 (1 - ε) with ha
  have ha1 : a < 1 := max_lt one_pos (by linarith)
  have hsub : Ioo a 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left (le_max_left _ _)
  have : (ae (volume.restrict (Ioo a 1))).NeBot :=
    ae_restrict_neBot.mpr (by simp [ha1])
  obtain ⟨t, hta, htS⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hsub hS)).exists
  refine ⟨t, ⟨hsub hta, htS⟩, ?_⟩
  rw [Real.dist_eq, abs_of_pos (by linarith [hta.2])]
  have : 1 - ε ≤ a := le_max_right _ _
  linarith [hta.1]

/-- Two solutions with horizon one whose velocities agree almost everywhere on `(0, 1) × ℝ³` have
the same velocity at time one. -/
theorem velocityL2Slice_one_eq_of_ae_eq
    {sol sol' : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)} (hT : (sol.T : ℝ) = 1)
    (hT' : (sol'.T : ℝ) = 1)
    (h : uncurry (velocity sol) =ᵐ[volume.restrict (Ioo 0 1 ×ˢ univ)]
      uncurry (velocity sol')) :
    WeakSolution.velocityL2Slice
        sol.toPressureRepresentativeLerayHopfSolution.toLerayHopfSolution.toWeakSolution 1 =
      WeakSolution.velocityL2Slice
        sol'.toPressureRepresentativeLerayHopfSolution.toLerayHopfSolution.toWeakSolution 1 := by
  set ws := sol.toPressureRepresentativeLerayHopfSolution.toLerayHopfSolution.toWeakSolution
  set ws' := sol'.toPressureRepresentativeLerayHopfSolution.toLerayHopfSolution.toWeakSolution
  rw [volume_restrict_Ioo_prod] at h
  have hae := Measure.ae_ae_of_ae_prod h
  -- the slices agree at almost every time of `(0, 1)`
  have hS : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      t ∈ {t | ws.velocityWeakL2Slice t = ws'.velocityWeakL2Slice t} := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht1
    have htT : t ∈ Icc 0 (ws.T : ℝ) := by
      change t ∈ Icc 0 (sol.T : ℝ)
      rw [hT]
      exact ⟨ht1.1.le, ht1.2.le⟩
    have htT' : t ∈ Icc 0 (ws'.T : ℝ) := by
      change t ∈ Icc 0 (sol'.T : ℝ)
      rw [hT']
      exact ⟨ht1.1.le, ht1.2.le⟩
    change toWeakSpace ℝ _ (ws.velocityL2Slice t) = toWeakSpace ℝ _ (ws'.velocityL2Slice t)
    congr 1
    refine Lp.ext ?_
    filter_upwards [ws.velocityL2Slice_apply_ae htT, ws'.velocityL2Slice_apply_ae htT', ht]
      with x h1 h2 h3
    rw [h1, h2]
    exact h3
  -- weak continuity on `[0, 1]` extends the equality to `t = 1`
  have hc := sol.toLerayHopfSolution.velocityWeakL2Slice_continuousOn
  have hc' := sol'.toLerayHopfSolution.velocityWeakL2Slice_continuousOn
  have hsub : insert 1 (Ioo 0 1 ∩ {t | ws.velocityWeakL2Slice t = ws'.velocityWeakL2Slice t}) ⊆
      Icc 0 (1 : ℝ) := insert_subset (right_mem_Icc.mpr zero_le_one)
    fun t ht ↦ ⟨ht.1.1.le, ht.1.2.le⟩
  have hT1 : (ws.T : ℝ) = 1 := hT
  have hT1' : (ws'.T : ℝ) = 1 := hT'
  rw [hT1] at hc
  rw [hT1'] at hc'
  have heq := Set.EqOn.of_subset_closure (fun _ ↦ And.right) (hc.mono hsub) (hc'.mono hsub)
    (subset_insert _ _) (insert_subset (one_mem_closure_of_ae hS) subset_closure)
    (mem_insert 1 _)
  exact (toWeakSpace ℝ _).injective heq

end NavierStokes.Nonuniqueness.Statement
