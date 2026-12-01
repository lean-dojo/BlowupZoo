/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Time.Gluing.WordGluing

/-!
# Shifting a time path

The forward transverse solve restarts at time `τ` and solves on
`[0, S - τ]` in elapsed time. The shift `t ↦ t - τ` carries that solution
back to `[τ, S]`. As a map between sup-norm spaces the shift is linear of
norm at most one, so Sobolev blocks in the external parameters do not grow.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
-/

public section

noncomputable section

namespace Euler.PacketTimePathGluing

open Set Euler.ParameterWordGevrey
open scoped ContDiff

variable {X E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] compactInterval

/-- The elapsed time `t ↦ t - τ` from `[τ, S]` to `[0, S - τ]`. -/
@[expose] def elapsedTime (S τ : ℝ) : C(Icc τ S, Icc (0 : ℝ) (S-τ)) :=
  ⟨fun t ↦ ⟨(t:ℝ)-τ, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 τ⟩,
    (continuous_subtype_val.sub continuous_const).subtype_mk _⟩

/-- Precomposition with the elapsed time, turning a path on `[0, S - τ]`
into a path on `[τ, S]`. -/
@[expose] def shiftPath (S τ : ℝ) : C(Icc (0 : ℝ) (S-τ), E) →L[ℝ] C(Icc τ S, E) :=
  ContinuousMap.compCLM ℝ E (elapsedTime S τ)

/-- The shifted path at `t` is the original path at `t - τ`. -/
theorem shiftPath_apply (S τ : ℝ) (u : C(Icc (0 : ℝ) (S - τ), E)) (t : Icc τ S) :
    shiftPath S τ u t = u ⟨(t:ℝ)-τ, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 τ⟩ :=
        by rfl

/-- The time shift has operator norm at most one. -/
private theorem shiftPath_norm_le_one (S τ : ℝ) : ‖shiftPath (E := E) S τ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).2
  intro t
  exact u.norm_coe_le_norm _

/-- The shifted path starts at `τ` with the initial value of the original
path. -/
theorem shiftPath_initial (S τ : ℝ) (hτS : τ ≤ S) (u : C(Icc (0 : ℝ) (S - τ), E)) :
    shiftPath S τ u ⟨τ, le_rfl, hτS⟩ = u ⟨0, le_rfl, sub_nonneg.mpr hτS⟩ := by
  simp only [shiftPath_apply, sub_self]

/-- Shifting in time does not increase the Sobolev blocks of a parameter family. -/
theorem shiftPath_block_bound [Fintype ι] (S τ : ℝ) (directions : ι → X) (q : ℕ)
    (f : X → C(Icc (0 : ℝ) (S - τ), E)) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) :
    block directions q (fun y ↦ shiftPath S τ (f y)) n x ≤ block directions q f n x :=
  block_comp_clm_le_of_norm_le_one directions q (shiftPath (E := E) S τ)
    (shiftPath_norm_le_one S τ) f hf n x

end Euler.PacketTimePathGluing
