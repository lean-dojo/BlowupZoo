/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.RowError

/-!
# Level 8's even table kernel as an instance of the kernel of the forcing rows

## Motivation

The node statements of `Forcing/RowError.lean` have many premises. Is there data that meets all
of them, and do the statements then give what level 8 proves for that data?

## The idea

Level 8's even sector with the March `Q` is such data. Its sector data, entry rows and moment
row satisfy `NodeInputs`. Its entry rows are two-sided of the types `entryIsSin` and within
`qRowsError` of twice the entries of the March `Q`. Its field rows are within `evenPsiError` of
the fields and within one unit of their reflections. Its moment row is within half a unit of the
moments. Level 8's caps `2 ^ 57` and `12 · 2 ^ 52` are the bounds `α = 2` and `γ = 12`. So the
premises of the general statements about the sector data, the entry rows, the field rows, the
moment row and the caps hold at `isSin = entryIsSin`. The premises about the tables and the flag
stay hypotheses, as in level 8, and the conclusions are level 8's two statements about a node of
the even table kernel.

## Main results

Two `example`s, no new name (scope: example, level 8's even sector with the March `Q`). Each has
the type of level 8's theorem (`type_of% @a`), so Lean reads the statement from level 8.

* The first `example` is the statement of level 8's `evenTableNode_facts`, from
  `abs_pairValue_sub_sinForm_le` and `abs_wTrig_sub_target_le_of_flag`.
* The second `example` is the statement of level 8's `evenTableNode_cs`, from `nodeOut_cs`.

## Relations

Uses level 8's `evenNodeInputs`, `psiModel_reflect_le`, `fieldTrig_psiModel_mod`,
`evenGramGroupData_end`, `continuous_normalizedEntry`, `continuous_evenFrame` (`NodeChain.lean`),
`isTwoSided_qHat`, `abs_trigSum_qHat_sub_le` (`QRowsError.lean`), `abs_trigSum_evenPsi_sub_le`
(`FieldRowsError.lean`), `abs_momentFixed48_sub_le` (`NodeRounding.lean`), `evenTabW`, `evenTabX`
(`TableNodeCS.lean`), all in `NavierStokes/Nonuniqueness/Ball/QGram/`. Nothing uses this module:
it is a check of the premises of `Forcing/RowError.lean`.

## What stays open

The odd sector is the same with `oddNodeInputs` and `abs_trigSum_oddPsi_sub_le`. For the data
of November 2026 the `NodeInputs`, the entry rows and the field rows are
`November.evenPsiNodeInputs`, `oddPsiNodeInputs`, `November.entryRowsAt_compensation`,
`November.abs_fieldTrig_evenPsi_sub_le` and `abs_fieldTrig_oddPsi_sub_le`;
`November.evenQ_node_cs` (`Forcing/EvenQNode.lean`) applies the node statement to the even ones.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- The statement of level 8's `evenTableNode_facts` from the general node statements at
`isSin = entryIsSin`: the value of a pair against the pairing of the rows of the kernel, and the
rows of a field against their target. The hypotheses are named as in level 8's theorem. -/
example : type_of% @evenTableNode_facts := by
  intro u v hv huv tab tcOf t εt τ Dt wc htab htfit htsupp hterr hτ hrefl hflag a b hab
  have hr0 : evenRadialValueAt 0 u v % 2 ^ (80 * 1257) < 2 ^ (80 * 1257) :=
    Nat.mod_lt _ (by positivity)
  have hr1 : evenRadialValueAt 1 u v % 2 ^ (80 * 1257) < 2 ^ (80 * 1257) :=
    Nat.mod_lt _ (by positivity)
  have hin := evenNodeInputs (u := u) hv hr0 hr1
  have hD : evenGramData.groups = evenGramGroupData := evenGramGroupLits_eq
  have hfield : ∀ (c : Fin 19) (I : Fin 3), ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel evenGramData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) evenCwOf angA0Of angA1Of c) I θ -
        psiScale * evenFrame c (32 * u / v) θ I| ≤ evenPsiError := by
    intro c I θ _
    rw [fieldTrig_psiModel_mod hD rfl evenGramGroupData_end]
    exact abs_trigSum_evenPsi_sub_le hv huv c I θ
  refine ⟨?_, fun i θ hθ ↦ ?_⟩
  · exact abs_pairValue_sub_sinForm_le (isSin := entryIsSin) hin
      (fun k _ ↦ abs_momentFixed48_sub_le k) (isTwoSided_qHat u v) htab htfit htsupp hflag
      (γ := 12) (ω := (wc : ℝ) / 2 ^ 56) (by norm_num)
      (by rw [div_mul_cancel₀ _ (by positivity)]) (show (a : ℕ) ≤ b from hab) b.isLt
      (fun J _ hq ↦ psiModel_reflect_le _ _ _ _ _ J hq) (hrefl b b.isLt)
  · exact abs_wTrig_sub_target_le_of_flag (isSin := entryIsSin) hin (isTwoSided_qHat u v) htab
      htfit htsupp hflag (α := 2) (γ := 12) (by norm_num) (by norm_num) a.isLt
      (fun s ↦ abs_trigSum_qHat_sub_le hv s θ) (fun I ↦ hfield a I θ hθ)
      (fun i ↦ hterr a a.isLt i θ hθ) (fun i ↦ hτ a a.isLt i θ hθ) i

/-- The statement of level 8's `evenTableNode_cs` from `nodeOut_cs` at `isSin = entryIsSin`: the
value of a pair against the integral of the exact targets, by Cauchy-Schwarz. -/
example : type_of% @evenTableNode_cs := by
  intro u v hv huv tab tcOf t εt τ Dt wc htab htfit htsupp htc hterr hτ hrefl hflag a b hab
    out rE ρ
  have hr0 : evenRadialValueAt 0 u v % 2 ^ (80 * 1257) < 2 ^ (80 * 1257) :=
    Nat.mod_lt _ (by positivity)
  have hr1 : evenRadialValueAt 1 u v % 2 ^ (80 * 1257) < 2 ^ (80 * 1257) :=
    Nat.mod_lt _ (by positivity)
  have hin := evenNodeInputs (u := u) hv hr0 hr1
  have hD : evenGramData.groups = evenGramGroupData := evenGramGroupLits_eq
  have hfield : ∀ (c : Fin 19) (I : Fin 3), ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel evenGramData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) evenCwOf angA0Of angA1Of c) I θ -
        psiScale * evenFrame c (32 * u / v) θ I| ≤ evenPsiError := by
    intro c I θ _
    rw [fieldTrig_psiModel_mod hD rfl evenGramGroupData_end]
    exact abs_trigSum_evenPsi_sub_le hv huv c I θ
  exact nodeOut_cs (isSin := entryIsSin) hin (fun k _ ↦ abs_momentFixed48_sub_le k)
    (isTwoSided_qHat u v) htab htfit htsupp hflag (α := 2) (γ := 12) (ω := (wc : ℝ) / 2 ^ 56)
    (by norm_num) (by norm_num) (by rw [div_mul_cancel₀ _ (by positivity)])
    (show (a : ℕ) ≤ b from hab) b.isLt
    (fun s ↦ continuous_normalizedEntry s _) (fun I ↦ continuous_evenFrame a _ I)
    (fun I ↦ continuous_evenFrame b _ I) (htc a) (htc b)
    (fun s θ _ ↦ abs_trigSum_qHat_sub_le hv s θ) (fun I θ hθ ↦ hfield a I θ hθ)
    (fun I θ hθ ↦ hfield b I θ hθ) (hterr a a.isLt) (hterr b b.isLt) (hτ a a.isLt) (hτ b b.isLt)
    (fun J _ hq ↦ psiModel_reflect_le _ _ _ _ _ J hq)
    (fun J _ hq ↦ psiModel_reflect_le _ _ _ _ _ J hq) (hrefl a a.isLt) (hrefl b b.isLt)

end NavierStokes.Nonuniqueness.Exact.Forcing
