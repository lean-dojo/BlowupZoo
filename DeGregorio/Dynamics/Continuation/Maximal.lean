/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.Chain

/-!
# A maximal normalized trajectory and the H¹ blowup alternative

A maximal chain of compatible H² segments has either unbounded durations or a
finite supremum. Its union is respectively a global trajectory or a finite
maximal segment. The terminal extension theorem rules out a bounded H¹ norm in
the finite case.

This constructs trajectories from a local seed. The weighted stability estimate
that excludes the finite case is applied in `Continuation.GlobalExistence`.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev

namespace DeGregorio

/-- A global endpoint-normalized trajectory from the datum `w₀`: on every
finite slab `[0, T]` it is a normalized local trajectory, and its vorticity
slices are bounded in H² on `[0, T]` with support in `[-10, 10]`. -/
structure GlobalNormalizedH2Trajectory (w₀ : ℝ → ℝ) where
  /-- The coupled vorticity and velocity. -/
  fields : Fields
  /-- The common endpoint normalization rate. -/
  rate : ℝ → ℝ
  /-- Every finite slab `[0, T]` is a normalized local trajectory. -/
  trajectory : ∀ T : ℝ, 0 < T → IsNormalizedLocalTrajectory w₀ fields rate T
  /-- The vorticity slices as L² classes. -/
  base : ℝ → DerivLp 1 2 univ
  /-- On each finite horizon the slices lie in one H² ball with support in
  `[-10, 10]`; the radius may depend on the horizon. -/
  locally_bounded : ∀ T : ℝ, 0 < T → ∃ B : NNReal, ∀ t ∈ Icc 0 T,
    base t ∈ supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B
  /-- The same fields are represented by the Sobolev base. -/
  representative : ∀ t : ℝ, 0 ≤ t →
    (oneDimensionalPushforwardL2 (base t) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ fields.vorticity x t

/-- The global trajectory solves the equal-rate rescaled PDE at every
positive time. -/
theorem GlobalNormalizedH2Trajectory.solution {w₀ : ℝ → ℝ}
    (g : GlobalNormalizedH2Trajectory w₀) :
    IsClassicalRescaledSolutionOn 1 g.fields g.rate g.rate (Ioi 0) :=
  .of_forall_mem fun t (ht : 0 < t) ↦
    ⟨Ioo 0 (t + 1), ⟨ht, by linarith⟩, (g.trajectory (t + 1) (by linarith)).solution⟩

namespace NormalizedH2Segment

variable {w₀ : ℝ → ℝ}

/-- A chain covering every nonnegative time gives a global trajectory with its
locally bounded H² graph. -/
private def globalOfChain {C : Set (NormalizedH2Segment w₀)} (hC : IsChain (· ≤ ·) C)
    (hcover : ∀ t : ℝ, 0 ≤ t → Covers C t) :
    GlobalNormalizedH2Trajectory w₀ where
  fields := chainFields C
  rate := chainRate C
  trajectory := fun T hT ↦ by
    obtain ⟨a, ha, hTa⟩ := hcover T hT.le
    exact chain_restriction hC ha ⟨hT, hTa.2⟩
  base := chainBase C
  locally_bounded := fun T hT ↦ by
    obtain ⟨a, ha, hTa⟩ := hcover T hT.le
    exact chain_locally_bounded hC ha ⟨hT, hTa.2⟩
  representative := fun t ht ↦ chain_representative hC (hcover t ht)

/-- A local segment has either a global extension or a finite maximal
extension with unbounded H¹ norm. Both alternatives extend the same seed. -/
theorem exists_global_or_maximal (seed : NormalizedH2Segment w₀) :
    (∃ g : GlobalNormalizedH2Trajectory w₀, ∀ t ∈ Ico 0 seed.duration,
      (∀ x, g.fields.vorticity x t = seed.fields.vorticity x t) ∧
      (∀ x, g.fields.velocity x t = seed.fields.velocity x t) ∧ g.rate t = seed.rate t) ∨
    ∃ a : NormalizedH2Segment w₀, seed ≤ a ∧ IsMax a ∧
      ∀ M : ℝ, ∃ t ∈ Ioo 0 a.duration, M <
        lpNorm (fun x ↦ a.fields.vorticity x t) 2 volume +
          lpNorm (deriv (fun x ↦ a.fields.vorticity x t)) 2 volume := by
  classical
  obtain ⟨C, hC, hseed⟩ :=
    (show IsChain (· ≤ ·) ({seed} : Set (NormalizedH2Segment w₀)) from
      IsChain.singleton).exists_maxChain
  have hmem : seed ∈ C := hseed (mem_singleton seed)
  let times : Set ℝ := duration '' C
  have hne : times.Nonempty := ⟨seed.duration, seed, hmem, rfl⟩
  by_cases hbounded : BddAbove times
  · let T : ℝ := sSup times
    have hT : 0 < T :=
      seed.trajectory.duration_pos.trans_le (le_csSup hbounded ⟨seed, hmem, rfl⟩)
    have hcover (t : ℝ) (ht : t ∈ Ico 0 T) : Covers C t := by
      obtain ⟨s, ⟨a, ha, rfl⟩, hta⟩ := exists_lt_of_lt_csSup hne ht.2
      exact ⟨a, ha, ht.1, hta⟩
    let a := ofChain hC.isChain hT hcover
    have hupper (c : NormalizedH2Segment w₀) (hc : c ∈ C) : c ≤ a :=
      le_ofChain hC.isChain hT hcover hc (le_csSup hbounded ⟨c, hc, rfl⟩)
    have hmax (b : NormalizedH2Segment w₀) (hab : a ≤ b) : b.duration ≤ a.duration := by
      have hi : IsChain (· ≤ ·) (insert b C) :=
        hC.isChain.insert fun c hc _ ↦ Or.inr ((hupper c hc).trans hab)
      have heq : C = insert b C := hC.2 hi (subset_insert b C)
      have hb : b ∈ C := heq.symm ▸ mem_insert b C
      exact le_csSup hbounded ⟨b, hb, rfl⟩
    have hmaximal : IsMax a := by
      intro b hab
      refine ⟨hmax b hab, fun t ht ↦ ?_⟩
      obtain ⟨hw, hu, hr⟩ := agree hab ⟨ht.1, ht.2.trans_le (hmax b hab)⟩
      exact ⟨fun x ↦ (hw x).symm, fun x ↦ (hu x).symm, hr.symm⟩
    exact Or.inr ⟨a, hupper seed hmem, hmaximal, a.unbounded_h1_of_no_extension hmax⟩
  · have hcover (t : ℝ) (ht : 0 ≤ t) : Covers C t := by
      obtain ⟨s, ⟨a, ha, rfl⟩, hta⟩ := not_bddAbove_iff.mp hbounded t
      exact ⟨a, ha, ht, hta⟩
    exact Or.inl ⟨globalOfChain hC.isChain hcover,
      fun _ ht ↦ chain_agree hC.isChain hmem ht⟩

end NormalizedH2Segment

end DeGregorio
