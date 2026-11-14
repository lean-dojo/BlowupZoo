/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Time.Gluing.PathGluing
public import Euler.Analysis.Parameters.Sobolev.Algebra.Linear

/-!
# Parameter derivatives of glued paths

The glued time path depends linearly on the pair of pieces, through the
gluing operator of `Time/Gluing/PathGluing`, and that operator has norm at
most one. Derivatives in the external parameters therefore pass through the
gluing, and every word sum or Sobolev block of the glued family is bounded
by the same quantity for the pieces, with no loss.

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

/-- The gluing operator applied to a matching pair is the glued path. -/
@[simp] theorem glueOperator_apply (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (u : Matching (E := E) S τ hτ0 hτS) :
    glueOperator S τ hτ0 hτS u = gluePath S τ hτ0 hτS u := by rfl

variable [Fintype ι]

/-- Gluing does not increase the Sobolev blocks of order `q`. The fixed `H⁶` bound is the case `q =
6`. -/
theorem glue_block_bound (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (directions : ι → X) (q : ℕ) (f : X → Matching (E := E) S τ hτ0 hτS)
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) :
    block directions q (fun y ↦ gluePath S τ hτ0 hτS (f y)) n x ≤
      block directions q f n x :=
  block_comp_clm_le_of_norm_le_one directions q (glueOperator (E := E) S τ hτ0 hτS)
    (glueOperator_norm_le_one S τ hτ0 hτS) f hf n x

end Euler.PacketTimePathGluing
