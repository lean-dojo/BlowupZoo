/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageCaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The families of modes of the first stages, with their words and weights

## Motivation

A first stage of the row program of the operator family of (4.77) of arXiv:2509.25116v3
(p. 43) is a rounded sum of data rows against the words of a family of modes at a node of the
mesh. Which facts about a family does a stage need, and do the eleven families of the 23
stages have them at every node of a mesh with sound words?

## The idea

Two facts about a family give everything that the stages use: the mode `κ_m(β)` lies within
`W_m 2⁻⁶²` of its word less the bias, and it is at most `W_m` in absolute value, for natural
weights `W_m`. They are kept as one record, `ModesNear`. The first fact gives the distance of
a stage from the exact stage. Both give the size of the coefficients, `W_m (2^62 + 1)`, and so
the fit of the stage in its slots. Each of the eleven families applies the lemma of its node
and its size, with the cast of its weight. The size of an entry of a stage does not depend on
the family: an entry is a quotient by `2^r` of a number of absolute value less than `2^(w-1)`.

## Main results

* `ModesNear` (structure), `ModesNear.mono`, `ModesNear.coef_le`, `ModesNear.abs_le_two_pow`
  (scope: all families, all angles): a family of modes with its words and natural weights,
  the size of its coefficients, and the bound `2^b` of the modes when the weights are at most
  `2^b`.
* `modesNear_evenMode`, `modesNear_evenModeDeriv`, `modesNear_evenModeDeriv2`,
  `modesNear_evenModeQuot`, `modesNear_pressModeDeriv`, `modesNear_cosQuotMode`,
  `modesNear_cos_two_mul`, `modesNear_sinMode`, `modesNear_sinModeDeriv`,
  `modesNear_profTransposed_sinMode`, `modesNear_profTransposed_sinModeDeriv` (scope: all
  meshes with sound words, all nodes): the eleven families of the 23 stages.
* `abs_stageEntry_le_of_fit` (scope: all first stages): an entry of a stage whose sum fits a
  slot of width `w` with the rounding offset is at most `2^(w-1-r)`.

## Relations

The node lemmas `abs_evenMode_node_sub_le` to `abs_cos_two_mul_node_sub_le` (`NodeModes.lean`),
`abs_profTransposed_sinMode_node_sub_le`, `abs_profTransposed_sinModeDeriv_node_sub_le`
(`OperatorStageNodes.lean`); the sizes `abs_evenMode_le` to
`abs_profTransposed_sinModeDeriv_le` and `abs_coef_sub_le_of_abs_le`
(`OperatorStageEntries.lean`); the casts `cast_stageWOne` to `cast_stageWPolarDeriv`
(`OperatorStageCaps.lean`); `stageEntry`, `stageSum` (`StageSound.lean`);
`Ball.abs_zShift_le_pow` (`Ball/QGram/NodeSound.lean`) and SymLean's `zShift_eq`. The record
of the November data applies them in `ExactCert/OperatorRows/NodeStages.lean`.

## What stays open

Nothing here. The statements are not applied to a record in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.SpectralProfile (betaBias betaCoefSin betaCoefDCos)
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv evenModeDeriv2 evenModeQuot
  pressModeDeriv cosQuotMode)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefSinE betaCoefDCosE
  betaCoefDDSinE betaCoefQE betaCoefDSinNegO betaCoefDCO)

/-! ### The size of an entry of a first stage -/

/-- **The size of an entry of a first stage from its fit.** If `s` times the sum of the stage
at the slot `k` fits a slot of width `w` with the rounding offset,
`|s S_k| + 2^(r-1) < 2^(w-1)`, and `w - 1 = b + r` with `r ≥ 1`, then the entry
`(s S_k + 2^(r-1)) / 2^r` is at most `2^b` in absolute value. -/
theorem abs_stageEntry_le_of_fit {s : ℤ} {w rows α r b : ℕ} {coef data : ℕ → ℕ} {k : ℕ}
    (hr : 1 ≤ r) (hb : w - 1 = b + r)
    (h : |s * stageSum w rows α coef data k| + 2 ^ (r - 1) < 2 ^ (w - 1)) :
    |stageEntry s w rows α r coef data k| ≤ 2 ^ b := by
  have h0 : (0 : ℤ) ≤ 2 ^ (r - 1) := by positivity
  have e : stageEntry s w rows α r coef data k =
      zShift r (s * stageSum w rows α coef data k) :=
    (zShift_eq r (s * stageSum w rows α coef data k)).symm
  rw [e]
  refine NavierStokes.Nonuniqueness.Ball.abs_zShift_le_pow hr ?_
  rw [← hb]
  linarith

/-! ### A family of modes with its words and its weights -/

/-- **A family of modes at an angle, with its words and natural weights.** For the rows
`m < rows`: the mode `κ_m(β)` is within `W_m 2⁻⁶²` of its word less the bias, `(coef_m - α) /
2^62`, and it is at most `W_m` in absolute value. These are the two facts about a family that
the first stages use: the first gives the distance of a stage from the exact stage, both give
the size of the coefficients and so the fit of the stage. -/
structure ModesNear (rows : ℕ) (κ : ℕ → ℝ → ℝ) (β : ℝ) (coef : ℕ → ℕ) (α : ℕ) (W : ℕ → ℕ) :
    Prop where
  /-- The mode is within `W m / 2^62` of its word less the bias over `2^62`. -/
  near : ∀ m < rows, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ((W m : ℕ) : ℝ) / 2 ^ 62
  /-- The mode is at most its weight in absolute value. -/
  size : ∀ m < rows, |κ m β| ≤ ((W m : ℕ) : ℝ)

namespace ModesNear

variable {rows : ℕ} {κ : ℕ → ℝ → ℝ} {β : ℝ} {coef : ℕ → ℕ} {α : ℕ} {W : ℕ → ℕ}

/-- A family on `rows` rows is a family on fewer rows. -/
theorem mono (h : ModesNear rows κ β coef α W) {n : ℕ} (hn : n ≤ rows) :
    ModesNear n κ β coef α W :=
  ⟨fun m hm ↦ h.near m (lt_of_lt_of_le hm hn), fun m hm ↦ h.size m (lt_of_lt_of_le hm hn)⟩

/-- **The size of the coefficients of a family**: the word less the bias is at most
`W_m (2^62 + 1)` in absolute value, the hypothesis `hcoef` of the fits of the first stages. -/
theorem coef_le (h : ModesNear rows κ β coef α W) :
    ∀ m < rows, |(coef m : ℤ) - α| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ) := fun m hm ↦
  abs_coef_sub_le_of_abs_le (ω := ((W m : ℕ) : ℝ)) (W := W m) rfl (h.near m hm) (h.size m hm)

/-- **The modes of a family with weights at most `2^b`** are at most `2^b` in absolute value. -/
theorem abs_le_two_pow (h : ModesNear rows κ β coef α W) {b : ℕ}
    (hW : ∀ m < rows, W m ≤ 2 ^ b) : ∀ m < rows, |κ m β| ≤ 2 ^ b := fun m hm ↦
  (h.size m hm).trans (by exact_mod_cast hW m hm)

end ModesNear

/-! ### The eleven families of the first stages at a node of a mesh with sound words -/

section Families

variable {N lit : ℕ}

/-- The family `sin ((2m+2)β)` at the node `a`, on the rows `m ≤ M`: words `betaCoefSinE`,
weight `1` (the stages `0, 1, 2`). -/
theorem modesNear_evenMode (hN : 0 < N) (hlit : WordsSound N lit) (a M : ℕ) :
    ModesNear (M + 1) evenMode (betaNode N a) (betaCoefSinE N M lit a) (betaBiasE M)
      stageWOne where
  near := fun m _ ↦ by
    rw [cast_stageWOne]
    exact abs_evenMode_node_sub_le hN hlit a M m
  size := fun m _ ↦ by
    rw [cast_stageWOne]
    exact abs_evenMode_le m _

/-- The family `(2m+2) cos ((2m+2)β)` at the node `a`, on the rows `m ≤ M`: words
`betaCoefDCosE`, weight `2m + 2` (the stages `3, 4, 5`). -/
theorem modesNear_evenModeDeriv (hN : 0 < N) (hlit : WordsSound N lit) (a M : ℕ) :
    ModesNear (M + 1) evenModeDeriv (betaNode N a) (betaCoefDCosE N M lit a) (betaBiasE M)
      stageWDeriv where
  near := fun m hm ↦ by
    rw [cast_stageWDeriv]
    exact abs_evenModeDeriv_node_sub_le hN hlit a (Nat.le_of_lt_add_one hm)
  size := fun m _ ↦ by
    rw [cast_stageWDeriv]
    exact abs_evenModeDeriv_le m _

/-- The family `-(2m+2)² sin ((2m+2)β)` at the node `a`, on the rows `m ≤ M`: words
`betaCoefDDSinE`, weight `(2m + 2)²` (the stages `6, 7, 8`). -/
theorem modesNear_evenModeDeriv2 (hN : 0 < N) (hlit : WordsSound N lit) (a M : ℕ) :
    ModesNear (M + 1) evenModeDeriv2 (betaNode N a) (betaCoefDDSinE N M lit a) (betaBiasE M)
      stageWDeriv2 where
  near := fun m hm ↦ by
    rw [cast_stageWDeriv2]
    exact abs_evenModeDeriv2_node_sub_le hN hlit a (Nat.le_of_lt_add_one hm)
  size := fun m _ ↦ by
    rw [cast_stageWDeriv2]
    exact abs_evenModeDeriv2_le m _

/-- The family of the quotients `sin ((2m+2)β) / sin β` at the node `a`, on the rows `m ≤ M`,
for `M < 2^14`: words `betaCoefQE`, weight `2m + 2` (the stages `9, 10, 11`). -/
theorem modesNear_evenModeQuot (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) {M : ℕ}
    (hM : M < 2 ^ 14) :
    ModesNear (M + 1) evenModeQuot (betaNode N a) (betaCoefQE N M lit a) (betaBiasE M)
      stageWDeriv where
  near := fun m hm ↦ by
    rw [cast_stageWDeriv]
    exact abs_evenModeQuot_node_sub_le hN hlit a hM (Nat.le_of_lt_add_one hm)
  size := fun m _ ↦ by
    rw [cast_stageWDeriv]
    exact abs_evenModeQuot_le m _

/-- The family `-(2m+1) sin ((2m+1)β)` at the node `a`, on the rows `m ≤ M`: words
`betaCoefDSinNegO`, weight `2m + 1` (the stage `12`). -/
theorem modesNear_pressModeDeriv (hN : 0 < N) (hlit : WordsSound N lit) (a M : ℕ) :
    ModesNear (M + 1) pressModeDeriv (betaNode N a) (betaCoefDSinNegO N M lit a) (betaBiasE M)
      stageWOdd where
  near := fun m hm ↦ by
    rw [cast_stageWOdd]
    exact abs_pressModeDeriv_node_sub_le hN hlit a (Nat.le_of_lt_add_one hm)
  size := fun m _ ↦ by
    rw [cast_stageWOdd]
    exact abs_pressModeDeriv_le m _

/-- The family of the quotients `cos ((2m+1)β) / cos β` at the node `a`, on the rows `m ≤ M`,
for `M < 2^14`: words `betaCoefDCO`, weight `2m + 1` (the stage `13`). -/
theorem modesNear_cosQuotMode (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) {M : ℕ}
    (hM : M < 2 ^ 14) :
    ModesNear (M + 1) cosQuotMode (betaNode N a) (betaCoefDCO N M lit a) (betaBiasE M)
      stageWOdd where
  near := fun m hm ↦ by
    rw [cast_stageWOdd]
    exact abs_cosQuotMode_node_sub_le hN hlit a hM (Nat.le_of_lt_add_one hm)
  size := fun m _ ↦ by
    rw [cast_stageWOdd]
    exact abs_cosQuotMode_le m _

/-- The family `cos (2mβ)` of the tables at the node `a`, on the rows `m ≤ M`: words
`betaCoefCosT`, weight `1` (the stages `14, 15, 16`). -/
theorem modesNear_cos_two_mul (hN : 0 < N) (hlit : WordsSound N lit) (a M : ℕ) :
    ModesNear (M + 1) (fun m β ↦ Real.cos (2 * (m : ℝ) * β)) (betaNode N a)
      (betaCoefCosT N M lit a) (betaBiasE M) stageWOne where
  near := fun m _ ↦ by
    rw [cast_stageWOne]
    exact abs_cos_two_mul_node_sub_le hN hlit a M m
  size := fun m _ ↦ by
    rw [cast_stageWOne]
    exact Real.abs_cos_le_one _

/-- The family `sin ((2m+1)β)` of a profile at the node `a`, on the rows `m < M`: words
`betaCoefSin`, weight `1` (the stages `17, 19`). -/
theorem modesNear_sinMode (hN : 0 < N) (hlit : WordsSound N lit) (a M : ℕ) :
    ModesNear M sinMode (betaNode N a) (betaCoefSin N M lit a) (betaBias M) stageWOne where
  near := fun m _ ↦ by
    rw [cast_stageWOne]
    exact abs_sinMode_node_sub_le hN hlit a M m
  size := fun m _ ↦ by
    rw [cast_stageWOne]
    exact abs_sinMode_le m _

/-- The family `(2m+1) cos ((2m+1)β)` of a profile at the node `a`, on the rows `m < M`: words
`betaCoefDCos`, weight `2m + 1` (the stages `20, 22`). -/
theorem modesNear_sinModeDeriv (hN : 0 < N) (hlit : WordsSound N lit) (a M : ℕ) :
    ModesNear M sinModeDeriv (betaNode N a) (betaCoefDCos N M lit a) (betaBias M) stageWOdd where
  near := fun m hm ↦ by
    rw [cast_stageWOdd]
    exact abs_sinModeDeriv_node_sub_le hN hlit a hm.le
  size := fun m _ ↦ by
    rw [cast_stageWOdd]
    exact abs_sinModeDeriv_le m _

/-- The transposed family of `sin ((2m+1)β)` at the node `a`, on the rows `i < N₁`: the
transposed words of `betaCoefSin` at the bias `(2 N₁ + 4)` times the bias of the modes, weight
`2i + 4` (the stage `18`). -/
theorem modesNear_profTransposed_sinMode (hN : 0 < N) (hlit : WordsSound N lit) (a N₁ : ℕ) :
    ModesNear N₁ (profTransposed sinMode) (betaNode N a)
      (polTransposed (betaCoefSin N N₁ lit a) (betaBias N₁) N₁) ((2 * N₁ + 4) * betaBias N₁)
      stageWPolar where
  near := fun i hi ↦ by
    rw [cast_stageWPolar]
    exact abs_profTransposed_sinMode_node_sub_le hN hlit a hi.le
  size := fun i _ ↦ by
    rw [cast_stageWPolar]
    exact abs_profTransposed_sinMode_le i _

/-- The transposed family of `(2m+1) cos ((2m+1)β)` at the node `a`, on the rows `i < N₁`: the
transposed words of `betaCoefDCos` at the bias `(2 N₁ + 4)` times the bias of the modes, weight
`3 (2i+1) + (i+1) (2(i+1)+1) + i (2(i-1)+1)` (the stage `21`). -/
theorem modesNear_profTransposed_sinModeDeriv (hN : 0 < N) (hlit : WordsSound N lit)
    (a N₁ : ℕ) :
    ModesNear N₁ (profTransposed sinModeDeriv) (betaNode N a)
      (polTransposed (betaCoefDCos N N₁ lit a) (betaBias N₁) N₁) ((2 * N₁ + 4) * betaBias N₁)
      stageWPolarDeriv where
  near := fun i hi ↦ by
    rw [cast_stageWPolarDeriv]
    exact abs_profTransposed_sinModeDeriv_node_sub_le hN hlit a hi
  size := fun i _ ↦ by
    rw [cast_stageWPolarDeriv]
    exact abs_profTransposed_sinModeDeriv_le i _

end Families

end NavierStokes.Nonuniqueness.Exact.InverseResidual
