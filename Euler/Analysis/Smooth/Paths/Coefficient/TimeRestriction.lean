/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

public import Euler.Analysis.Volterra.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Restricting paths to initial and tail intervals

A path on `[0, S]` restricts to the initial interval `[0, τ]` and, after shifting by `τ`, to the
tail `[0, S - τ]`. Both restrictions are bounded linear maps and commute with clamping to the real
line, so one-sided derivatives pass to them.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeIntervalRestriction

open Set Euler.VolterraConvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The inclusion `[0, τ] → [0, S]`. -/
@[expose] def initialInclusion (S τ : ℝ) (hτS : τ ≤ S) : C(Icc (0 : ℝ) τ, Icc (0 : ℝ) S) :=
  ⟨fun t ↦ ⟨t, t.property.1, t.property.2.trans hτS⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The shifted inclusion `[0, S - τ] → [0, S]`, `t ↦ t + τ`. -/
@[expose] def tailInclusion (S τ : ℝ) (hτ : 0 ≤ τ) : C(Icc (0 : ℝ) (S - τ), Icc (0 : ℝ) S) :=
  ⟨fun t ↦ ⟨τ + t, add_nonneg hτ t.property.1, by linarith [t.property.2]⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

/-- Restriction of a path to `[0, τ]`. -/
@[expose] def initialPath (S τ : ℝ) (hτS : τ ≤ S) : C(Icc (0 : ℝ) S, V) →L[ℝ] C(Icc (0 : ℝ) τ, V) :=
  ContinuousMap.compCLM ℝ V (initialInclusion S τ hτS)

/-- Restriction of a path to `[τ, S]`, shifted to start at zero. -/
@[expose]
def tailPath (S τ : ℝ) (hτ : 0 ≤ τ) : C(Icc (0 : ℝ) S, V) →L[ℝ] C(Icc (0 : ℝ) (S - τ), V) :=
  ContinuousMap.compCLM ℝ V (tailInclusion S τ hτ)

/-- On `[0, τ]` the clamped initial restriction is the clamped path. -/
theorem initial_extend (S τ : ℝ) (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτS : τ ≤ S)
    (A : C(Icc (0 : ℝ) S, V)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
    extendPath τ hτ (initialPath S τ hτS A) t = extendPath S hS A t := by
  simp only [extendPath, projIcc_of_mem hτ ht, initialPath, ContinuousMap.compCLM_apply,
    ContinuousMap.comp_apply, initialInclusion]
  rw [projIcc_of_mem hS ⟨ht.1, ht.2.trans hτS⟩]
  rfl

/-- On `[0, S - τ]` the clamped tail restriction is the clamped path at `t + τ`. -/
private theorem tail_extend (S τ : ℝ) (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτS : τ ≤ S)
    (A : C(Icc (0 : ℝ) S, V)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (S - τ)) :
    extendPath (S - τ) (sub_nonneg.mpr hτS) (tailPath S τ hτ A) t = extendPath S hS A (τ + t) := by
  have hs : τ + t ∈ Icc (0 : ℝ) S := ⟨add_nonneg hτ ht.1, by linarith [ht.2]⟩
  simp only [extendPath, projIcc_of_mem (sub_nonneg.mpr hτS) ht, tailPath,
      ContinuousMap.compCLM_apply,
    ContinuousMap.comp_apply, tailInclusion, projIcc_of_mem hS hs]
  rfl

/-- A within-time derivative restricts to the closed history interval. -/
theorem initialPath_hasDerivWithinAt (S τ : ℝ) (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτS : τ ≤ S)
    (A A₁ : C(Icc (0 : ℝ) S, V))
    (hd : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt (extendPath S hS A)
      (extendPath S hS A₁ t) (Icc (0 : ℝ) S) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
    HasDerivWithinAt (extendPath τ hτ (initialPath S τ hτS A))
      (extendPath τ hτ (initialPath S τ hτS A₁) t) (Icc (0 : ℝ) τ) t := by
  rw [initial_extend S τ hS hτ hτS A₁ t ht]
  exact ((hd t ⟨ht.1, ht.2.trans hτS⟩).mono (Icc_subset_Icc le_rfl hτS)).congr_of_mem
    (fun s hs ↦ initial_extend S τ hS hτ hτS A s hs) ht

/-- Translation of the time variable has derivative one, including the
within-derivatives at both ends of the forward interval. -/
theorem tailPath_hasDerivWithinAt (S τ : ℝ) (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτS : τ ≤ S)
    (A A₁ : C(Icc (0 : ℝ) S, V))
    (hd : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt (extendPath S hS A)
      (extendPath S hS A₁ t) (Icc (0 : ℝ) S) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (S - τ)) :
    HasDerivWithinAt (extendPath (S - τ) (sub_nonneg.mpr hτS) (tailPath S τ hτ A))
      (extendPath (S - τ) (sub_nonneg.mpr hτS) (tailPath S τ hτ A₁) t) (Icc (0 : ℝ) (S - τ)) t := by
  have hm : MapsTo (fun s : ℝ ↦ τ + s) (Icc (0 : ℝ) (S - τ)) (Icc (0 : ℝ) S) := by
    intro s hs
    exact ⟨add_nonneg hτ hs.1, by linarith [hs.2]⟩
  have hc := (hd (τ + t) (hm ht)).scomp t ((hasDerivAt_id t).const_add τ).hasDerivWithinAt hm
  rw [tail_extend S τ hS hτ hτS A₁ t ht]
  simpa only [one_smul] using hc.congr_of_mem
    (fun s hs ↦ tail_extend S τ hS hτ hτS A s hs) ht

end Euler.TimeIntervalRestriction
