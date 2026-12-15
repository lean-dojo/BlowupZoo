module

public import BoussinesqBlowup.Boundary.FiniteRank.Bounds
import BoussinesqBlowup.Boundary.Interfaces.Weights

/-!
# The energy domain for a pure vorticity

## Motivation
Which scalar vorticities lie in the domain of the velocity functional?

## The idea
Remove the two zero state components and the strictly positive finite scales. The four
remaining seminorms satisfy the triangle and scalar inequalities separately.

## Main results
* `pureVorticity_energy₃_lt_top_iff` (all): the four finiteness tests.
* `finiteVorticityEnergy` (all): the resulting real vector subspace.

## Relations
Uses `weightedHolder_add_le` and `weightedNorm_add_le` and their scalar counterparts.
The subspace applies to the frozen error and the evolved error convolution.

## What stays open
The tests do not give a numerical bound for any operator on the subspace.
-/

@[expose] public noncomputable section

open PDE Set
open scoped ENNReal
namespace Boussinesq.BoundaryBlowup

/-- Exactly four finite scalar seminorms define the pure-vorticity energy domain. -/
theorem pureVorticity_energy₃_lt_top_iff (f : ℝ^2 → ℝ) : energy₃ ⟨f, 0, 0⟩ < ⊤ ↔
    weightedNorm f (decayWeight 0) < ⊤ ∧ weightedHolder 0 f < ⊤ ∧
    weightedNorm f axisWeight < ⊤ ∧ weightedNorm f (growWeight 0) < ⊤ := by
  have scale {c : ℝ} (hc : 0 < c) (v : ℝ≥0∞) : ENNReal.ofReal c * v < ⊤ ↔ v < ⊤ := by
    refine ⟨fun h ↦ ?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top⟩
    rcases ENNReal.mul_lt_top_iff.mp h with h | h | h
    · exact h.2
    · exact False.elim ((ENNReal.ofReal_pos.mpr hc).ne' h)
    · simp [h]
  have hc : 0 < (holderCoupling : ℝ)⁻¹ := by norm_num [holderCoupling]
  have hg : 0 < (growScale 0 : ℝ) := by norm_num [growScale]
  simp [energy₃, energy₂, energy₁, PerturbationState.component, weightedNorm_zero,
    weightedHolder_zero, max_lt_iff, scale hc, scale (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)),
    scale (holderScale_pos 0), scale hg]
  tauto

/-- The finite pure-vorticity energy class, as an algebraic subspace of scalar fields. -/
def finiteVorticityEnergy : Submodule ℝ (ℝ^2 → ℝ) where
  carrier := {f | energy₃ ⟨f, 0, 0⟩ < ⊤}
  zero_mem' := (pureVorticity_energy₃_lt_top_iff _).2 (by
    simp [weightedNorm_zero, weightedHolder_zero])
  add_mem' := by
    intro f g hf hg
    obtain ⟨hfd, hfh, hfa, hfg⟩ := (pureVorticity_energy₃_lt_top_iff _).1 hf
    obtain ⟨hgd, hgh, hga, hgg⟩ := (pureVorticity_energy₃_lt_top_iff _).1 hg
    have add (ρ) (h₁ : weightedNorm f ρ < ⊤) (h₂ : weightedNorm g ρ < ⊤) :=
      (weightedNorm_add_le f g ρ).trans_lt (ENNReal.add_lt_top.2 ⟨h₁, h₂⟩)
    exact (pureVorticity_energy₃_lt_top_iff _).2 ⟨add _ hfd hgd,
      (weightedHolder_add_le 0 f g).trans_lt (ENNReal.add_lt_top.2 ⟨hfh, hgh⟩),
      add _ hfa hga, add _ hfg hgg⟩
  smul_mem' := by
    intro c f hf
    obtain ⟨hd, hh, ha, hg⟩ := (pureVorticity_energy₃_lt_top_iff _).1 hf
    have smul (ρ) (h : weightedNorm f ρ < ⊤) := (weightedNorm_smul_le c f ρ).trans_lt
      (ENNReal.mul_lt_top (by finiteness) h)
    exact (pureVorticity_energy₃_lt_top_iff _).2 ⟨smul _ hd,
      (weightedHolder_smul_le 0 c f).trans_lt (ENNReal.mul_lt_top (by finiteness) hh),
      smul _ ha, smul _ hg⟩

end Boussinesq.BoundaryBlowup
