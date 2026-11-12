/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Gluing.Interval
public import Euler.Analysis.Parameters.Word.Calculus

/-!
# Gluing two continuous paths

The time-stepping argument builds a solution on `[0, S]` from a solution on `[0, τ]` and one on
`[τ, S]` that agree at `τ`. The gluing is a bounded linear map. A pair of paths lives in the product
of the two sup-norm spaces, the pairs that agree at `τ` form the kernel of the jump map `mismatch`,
and `glueOperator` sends such a pair to the glued path on `[0, S]`. The operator has norm at most
one, so the glued path inherits every sup-norm bound of its pieces.

## Main definitions

* `Pair`: pairs of paths on `[0, τ]` and `[τ, S]`.
* `mismatch`: the jump of a pair at `τ`.
* `Matching`: the pairs that agree at `τ`.
* `glueOperator`: gluing as a bounded linear map.

## Main results

* `glueOperator_norm_le_one`: the gluing operator has norm at most one.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5: the history piece on `[0, t₀]` and the forward piece, which agree at `t₀`.
-/

public section

noncomputable section

namespace Euler.PacketTimePathGluing

open Set Euler.TimeIntervalGlue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed intervals are compact, so continuous maps on them carry the sup norm. -/
local instance compactInterval (a b : ℝ) : CompactSpace (Icc a b) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- A pair of continuous paths, one on `[0, τ]` and one on `[τ, S]`, with
the product sup norm. -/
abbrev Pair (S τ : ℝ) (E : Type*) [TopologicalSpace E] :=
  C(Icc (0 : ℝ) τ, E) × C(Icc τ S, E)

/-- The jump `u₁ τ - u₂ τ` of a path pair at the junction time, as a bounded
linear map. -/
@[expose] def mismatch (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S) : Pair S τ E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ ⟨τ, hτ0, le_rfl⟩).comp
      (ContinuousLinearMap.fst ℝ C(Icc (0 : ℝ) τ, E) C(Icc τ S, E))-
    (ContinuousMap.evalCLM ℝ ⟨τ, le_rfl, hτS⟩).comp
      (ContinuousLinearMap.snd ℝ C(Icc (0 : ℝ) τ, E) C(Icc τ S, E))

/-- Path pairs whose two pieces agree at the junction time `τ`. -/
abbrev Matching (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S) : Submodule ℝ (Pair S τ E) :=
  (mismatch (E := E) S τ hτ0 hτS).ker

/-- A matching pair takes the same value at `τ` from both sides. -/
private theorem matching_values (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (u : Matching (E := E) S τ hτ0 hτS) :
    u.val.1 ⟨τ, hτ0, le_rfl⟩=u.val.2 ⟨τ, le_rfl, hτS⟩ := by
  have h : mismatch S τ hτ0 hτS u.val=0 := u.property
  exact sub_eq_zero.mp h

/-- The continuous path on `[0, S]` that follows the first piece up to `τ`
and the second after it. -/
@[expose] def gluePath (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (u : Matching (E := E) S τ hτ0 hτS) : C(Icc (0 : ℝ) S, E) :=
  ⟨fun t ↦ glue τ (fun r ↦ u.val.1 (projIcc 0 τ hτ0 r))
      (fun r ↦ u.val.2 (projIcc τ S hτS r)) t,
    (glue_continuous τ _ _ (by
      simpa only [Function.comp_def, projIcc_of_mem hτ0 ⟨hτ0, le_rfl⟩,
        projIcc_of_mem hτS ⟨le_rfl, hτS⟩] using matching_values S τ hτ0 hτS u)
      (u.val.1.continuous.comp continuous_projIcc)
      (u.val.2.continuous.comp continuous_projIcc)).comp continuous_subtype_val⟩

/-- Gluing does not increase the sup norm. -/
private theorem gluePath_norm_le (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (u : Matching (E := E) S τ hτ0 hτS) : ‖gluePath S τ hτ0 hτS u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).2
  intro t
  change ‖glue τ (fun r ↦ u.val.1 (projIcc 0 τ hτ0 r))
    (fun r ↦ u.val.2 (projIcc τ S hτS r)) t‖ ≤ ‖u‖
  by_cases ht : (t : ℝ) ≤ τ
  · rw [glue_left τ _ _ t ht]
    exact (u.val.1.norm_coe_le_norm _).trans (norm_fst_le u.val)
  · simp only [glue, ht, ite_false]
    exact (u.val.2.norm_coe_le_norm _).trans (norm_snd_le u.val)

/-- Gluing as a bounded linear map from matching pairs to paths on `[0, S]`,
with bound one. -/
@[expose] def glueOperator (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S) :
    Matching (E := E) S τ hτ0 hτS →L[ℝ] C(Icc (0 : ℝ) S, E) :=
  ({ toFun := gluePath S τ hτ0 hτS
     map_add' := by
       intro u v
       ext t
       by_cases ht : (t : ℝ) ≤ τ <;> simp [gluePath, glue, ht]
     map_smul' := by
       intro c u
       ext t
       by_cases ht : (t : ℝ) ≤ τ <;> simp [gluePath, glue, ht] } :
      Matching (E := E) S τ hτ0 hτS →ₗ[ℝ] C(Icc (0 : ℝ) S, E)).mkContinuous
    1 (fun u ↦ by
      change ‖gluePath S τ hτ0 hτS u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using gluePath_norm_le S τ hτ0 hτS u)

/-- The gluing operator has operator norm at most one. -/
theorem glueOperator_norm_le_one (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S) :
    ‖glueOperator (E := E) S τ hτ0 hτS‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖gluePath S τ hτ0 hτS u‖ ≤ 1 * ‖u‖
  simpa only [one_mul] using gluePath_norm_le S τ hτ0 hτS u

end Euler.PacketTimePathGluing
