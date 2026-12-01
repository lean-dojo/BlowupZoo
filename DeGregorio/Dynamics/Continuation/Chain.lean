/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.Segment
public import Mathlib.Order.Zorn

/-!
# Unions of compatible normalized H² segments

Restriction orders the coupled trajectories. A chain determines
unambiguous fields and rate wherever one of its segments exists. Each shorter
closed slab lies in one member, so the union inherits the PDE and local
H² bounds. No uniqueness of independently constructed solutions is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev

namespace DeGregorio.NormalizedH2Segment

variable {w₀ : ℝ → ℝ}

/-- A time is covered when some member exists strictly beyond it. -/
def Covers (C : Set (NormalizedH2Segment w₀)) (t : ℝ) : Prop :=
  ∃ a ∈ C, t ∈ Ico 0 a.duration

/-- The two coupled fields selected from a covering member of a chain. -/
def chainFields (C : Set (NormalizedH2Segment w₀)) : Fields := by
  classical
  exact {
    vorticity := fun x t ↦ if h : Covers C t then h.choose.fields.vorticity x t else 0
    velocity := fun x t ↦ if h : Covers C t then h.choose.fields.velocity x t else 0 }

/-- The common normalization rate selected from the same covering member. -/
def chainRate (C : Set (NormalizedH2Segment w₀)) (t : ℝ) : ℝ := by
  classical
  exact if h : Covers C t then h.choose.rate t else 0

/-- The L² base selected from the same covering member. -/
def chainBase (C : Set (NormalizedH2Segment w₀)) (t : ℝ) : DerivLp 1 2 univ := by
  classical
  exact if h : Covers C t then h.choose.base t else 0

/-- Comparability makes the selected fields independent of the covering member. -/
theorem chain_agree {C : Set (NormalizedH2Segment w₀)} (hC : IsChain (· ≤ ·) C)
    {a : NormalizedH2Segment w₀} (ha : a ∈ C) {t : ℝ} (ht : t ∈ Ico 0 a.duration) :
    (∀ x, (chainFields C).vorticity x t = a.fields.vorticity x t) ∧
    (∀ x, (chainFields C).velocity x t = a.fields.velocity x t) ∧
      chainRate C t = a.rate t := by
  have hc : Covers C t := ⟨a, ha, ht⟩
  have hb := hc.choose_spec
  simp only [chainFields, chainRate, dite_eq_left hc]
  rcases hC.total ha hb.1 with hab | hba
  · exact hab.2 t ht
  · obtain ⟨hw, hu, hr⟩ := hba.2 t hb.2
    exact ⟨fun x ↦ (hw x).symm, fun x ↦ (hu x).symm, hr.symm⟩

/-- The selected L² base is also independent of the covering member, because
both bases represent the same vorticity. -/
private theorem chainBase_eq {C : Set (NormalizedH2Segment w₀)} (hC : IsChain (· ≤ ·) C)
    {a : NormalizedH2Segment w₀} (ha : a ∈ C) {t : ℝ} (ht : t ∈ Ico 0 a.duration) :
    chainBase C t = a.base t := by
  have hc : Covers C t := ⟨a, ha, ht⟩
  have hb := hc.choose_spec
  apply oneDimensionalPushforwardL2.injective
  apply Lp.ext
  have heq (x : ℝ) : hc.choose.fields.vorticity x t = a.fields.vorticity x t := by
    simpa only [chainFields, dite_eq_left hc] using (chain_agree hC ha ht).1 x
  simpa only [chainBase, dite_eq_left hc] using
    ((hc.choose.representative t hb.2).trans (.of_forall heq)).trans
      (a.representative t ht).symm

/-- Every shorter closed slab of a covering member is a closed slab
of the union, including the original datum and normalization. -/
theorem chain_restriction {C : Set (NormalizedH2Segment w₀)}
    (hC : IsChain (· ≤ ·) C) {a : NormalizedH2Segment w₀} (ha : a ∈ C)
    {s : ℝ} (hs : s ∈ Ioo 0 a.duration) :
    IsNormalizedLocalTrajectory w₀ (chainFields C) (chainRate C) s :=
  (a.trajectory.restriction s hs).congr fun _ ht ↦
    chain_agree hC ha ⟨ht.1, ht.2.trans_lt hs.2⟩

/-- A covering member supplies a uniform supported H² bound on a shorter
closed slab of the union. -/
theorem chain_locally_bounded {C : Set (NormalizedH2Segment w₀)}
    (hC : IsChain (· ≤ ·) C) {a : NormalizedH2Segment w₀} (ha : a ∈ C)
    {s : ℝ} (hs : s ∈ Ioo 0 a.duration) :
    ∃ B : NNReal, ∀ t ∈ Icc 0 s,
      chainBase C t ∈ supportedHkBaseBall 1 2 univ
        (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B := by
  obtain ⟨B, hB⟩ := a.locally_bounded s hs
  refine ⟨B, fun t ht ↦ ?_⟩
  rw [chainBase_eq hC ha ⟨ht.1, ht.2.trans_lt hs.2⟩]
  exact hB t ht

/-- The union base represents the union's vorticity at every covered time. -/
theorem chain_representative {C : Set (NormalizedH2Segment w₀)}
    (hC : IsChain (· ≤ ·) C) {t : ℝ} (ht : Covers C t) :
    (oneDimensionalPushforwardL2 (chainBase C t) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (chainFields C).vorticity x t := by
  obtain ⟨a, ha, hta⟩ := ht
  rw [chainBase_eq hC ha hta]
  exact (a.representative t hta).trans
    (.of_forall fun x ↦ ((chain_agree hC ha hta).1 x).symm)

/-- A chain covering a finite half-open interval constructs its H²
segment. Every analytic property is inherited on shorter closed slabs. -/
def ofChain {C : Set (NormalizedH2Segment w₀)} (hC : IsChain (· ≤ ·) C)
    {T : ℝ} (hT : 0 < T) (hcover : ∀ t ∈ Ico 0 T, Covers C t) :
    NormalizedH2Segment w₀ where
  fields := chainFields C
  rate := chainRate C
  duration := T
  trajectory := ⟨hT, fun s hs ↦ by
    obtain ⟨a, ha, hsa⟩ := hcover s (Ioo_subset_Ico_self hs)
    exact chain_restriction hC ha ⟨hs.1, hsa.2⟩⟩
  base := chainBase C
  locally_bounded := fun s hs ↦ by
    obtain ⟨a, ha, hsa⟩ := hcover s (Ioo_subset_Ico_self hs)
    exact chain_locally_bounded hC ha ⟨hs.1, hsa.2⟩
  representative := fun t ht ↦ chain_representative hC (hcover t ht)

/-- A member ending no later than the union horizon is a restriction of the
constructed union segment. -/
theorem le_ofChain {C : Set (NormalizedH2Segment w₀)} (hC : IsChain (· ≤ ·) C)
    {T : ℝ} (hT : 0 < T) (hcover : ∀ t ∈ Ico 0 T, Covers C t)
    {a : NormalizedH2Segment w₀} (ha : a ∈ C) (hTbound : a.duration ≤ T) :
    a ≤ ofChain hC hT hcover :=
  ⟨hTbound, fun _ ht ↦ chain_agree hC ha ht⟩

end DeGregorio.NormalizedH2Segment
