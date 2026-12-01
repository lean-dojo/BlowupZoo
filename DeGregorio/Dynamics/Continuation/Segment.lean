/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.Extension
public import DeGregorio.Dynamics.Continuation.Restriction
public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.SupportedRepresentative

/-!
# Normalized H² trajectory segments

A segment records a finite half-open trajectory and its locally
bounded H² base. The order is restriction of the two fields and common rate,
not equality of arbitrary extensions outside the time interval. The terminal
extension theorem returns another segment in this same class.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev

namespace DeGregorio

/-- A finite normalized trajectory in the locally bounded H² class.
No uniform H¹ bound or weighted stability property is included. -/
structure NormalizedH2Segment (w₀ : ℝ → ℝ) where
  /-- The two coupled fields. -/
  fields : Fields
  /-- Their common endpoint normalization rate. -/
  rate : ℝ → ℝ
  /-- The finite, excluded terminal time. -/
  duration : ℝ
  /-- The equation and normalized shape on all shorter closed slabs. -/
  trajectory : IsNormalizedHalfOpenTrajectory w₀ fields rate duration
  /-- The L² base of the weak Sobolev graph. -/
  base : ℝ → DerivLp 1 2 univ
  /-- H² is bounded on every shorter closed interval, including time zero. -/
  locally_bounded : ∀ s ∈ Ioo 0 duration, ∃ B : NNReal, ∀ t ∈ Icc 0 s,
    base t ∈ supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B
  /-- The graph base is the vorticity, not an auxiliary solution. -/
  representative : ∀ t ∈ Ico 0 duration,
    (oneDimensionalPushforwardL2 (base t) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ fields.vorticity x t

namespace NormalizedH2Segment

variable {w₀ : ℝ → ℝ}

/-- One segment is the restriction of another on its entire half-open interval. -/
def IsRestriction (a b : NormalizedH2Segment w₀) : Prop :=
  a.duration ≤ b.duration ∧ ∀ t ∈ Ico 0 a.duration,
    (∀ x, b.fields.vorticity x t = a.fields.vorticity x t) ∧
    (∀ x, b.fields.velocity x t = a.fields.velocity x t) ∧ b.rate t = a.rate t

instance : Preorder (NormalizedH2Segment w₀) where
  le := IsRestriction
  le_refl a := ⟨le_rfl, fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1, fun t ht ↦ by
    obtain ⟨hw, hu, hr⟩ := hbc.2 t ⟨ht.1, ht.2.trans_le hab.1⟩
    obtain ⟨hw', hu', hr'⟩ := hab.2 t ht
    exact ⟨fun x ↦ (hw x).trans (hw' x), fun x ↦ (hu x).trans (hu' x), hr.trans hr'⟩⟩

/-- Restriction cannot increase duration. -/
theorem duration_le {a b : NormalizedH2Segment w₀} (h : a ≤ b) :
    a.duration ≤ b.duration := h.1

/-- Restriction preserves both fields and the rate at every earlier time. -/
theorem agree {a b : NormalizedH2Segment w₀} (h : a ≤ b) {t : ℝ}
    (ht : t ∈ Ico 0 a.duration) :
    (∀ x, b.fields.vorticity x t = a.fields.vorticity x t) ∧
    (∀ x, b.fields.velocity x t = a.fields.velocity x t) ∧ b.rate t = a.rate t :=
  h.2 t ht

/-- A closed trajectory with a constructed bounded H² graph gives a
segment. Its pointwise support supplies the supported-ball condition. -/
def ofClosed {fields : Fields} {ρ : ℝ → ℝ} {T K : ℝ}
    (h : IsNormalizedLocalTrajectory w₀ fields ρ T)
    (V : Icc (0 : ℝ) T → W^{2,2}(ℝ^1)) (hK : 0 ≤ K)
    (hV : ∀ t, ‖V t‖ ≤ K)
    (hrep : ∀ t, (oneDimensionalPushforwardL2 (wkpBaseCoordinateCLM (V t)) : ℝ → ℝ)
      =ᵐ[volume] fun x ↦ fields.vorticity x t) :
    NormalizedH2Segment w₀ := by
  classical
  let F : ℝ → DerivLp 1 2 univ := fun t ↦
    if ht : t ∈ Icc 0 T then wkpBaseCoordinateCLM (V ⟨t, ht⟩) else 0
  refine ⟨fields, ρ, T, h.half_open, F, ?_, ?_⟩
  · intro s hs
    refine ⟨⟨K, hK⟩, fun t ht ↦ ?_⟩
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hs.2.le⟩
    simp only [F, dite_eq_left htT]
    exact Iteration.mem_supportedHkBaseBall_of_real_representative measurableSet_Icc
      ⟨V ⟨t, htT⟩, hV ⟨t, htT⟩, rfl⟩ (hrep ⟨t, htT⟩)
      (subset_closure.trans (h.support t htT))
  · intro t ht
    simpa only [F, dite_eq_left (Ico_subset_Icc_self ht)] using
      hrep ⟨t, Ico_subset_Icc_self ht⟩

/-- H¹ control produces a strictly longer segment in the same H²
class. Thus the regularity contract is preserved by terminal restart. -/
theorem exists_extension (a : NormalizedH2Segment w₀) {M : ℝ}
    (hH1 : ∀ t ∈ Ioo 0 a.duration,
      lpNorm (fun x ↦ a.fields.vorticity x t) 2 volume +
        lpNorm (deriv (fun x ↦ a.fields.vorticity x t)) 2 volume ≤ M) :
    ∃ b : NormalizedH2Segment w₀, a ≤ b ∧ a.duration < b.duration := by
  obtain ⟨fields, ρ, T, hT, h, heq, _, _, K, V, hK, hV, hrep⟩ :=
    a.trajectory.exists_extension a.locally_bounded a.representative hH1
  exact ⟨ofClosed h V hK hV hrep, ⟨hT.le, heq⟩, hT⟩

/-- A segment admitting no strictly longer segment has unbounded H¹
norm. This is a finite-time obstruction in the constructed H² class. -/
theorem unbounded_h1_of_no_extension (a : NormalizedH2Segment w₀)
    (hmax : ∀ b : NormalizedH2Segment w₀, a ≤ b → b.duration ≤ a.duration) (M : ℝ) :
    ∃ t ∈ Ioo 0 a.duration, M <
      lpNorm (fun x ↦ a.fields.vorticity x t) 2 volume +
        lpNorm (deriv (fun x ↦ a.fields.vorticity x t)) 2 volume := by
  by_contra! hbound
  obtain ⟨b, hab, hT⟩ := a.exists_extension hbound
  exact hT.not_ge (hmax b hab)

end NormalizedH2Segment

end DeGregorio
