/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageModes
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageNear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The node of the row program of a stored odd field: words, weights and records

## Motivation

The first stages of the row program of the residual of a stored odd field of Hou, Wang and
Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) are near their exact values if, at the node,
the numbers of the ten mode families stand for the families with natural weights
(`ModesNear`), the numbers are at most twice their bias, and the two words of the node stand
for `sin β` and `cos β` (`NodeWords`). All of this is a property of the words of the node.
Which one hypothesis about the words gives it, with which weights?

## The idea

The hypothesis is `WordsSoundAt N lit a β F u`: the stored cosines and sines of the node `a`
are within `u 2⁻⁶²` of `cos (kβ)`, `sin (kβ)` for the frequencies `k ≤ F`, and within `2⁻⁶²`
at the frequency `1`. The tolerance is a natural number `u ≥ 1` of units of `2⁻⁶²`, so that
the weights are natural numbers.

* Distances. Each of the ten functions is within `w_m` times the tolerance of its number
  (`StageModes.lean`), with `w_m` equal to `1`, `2m+2`, `(2m+2)²`, `2m+2`, `2m+2` for the
  family `sin ((2m+2)β)` and `1`, `2m+1`, `(2m+1)²`, `2M+4`, `2m+1` for `cos ((2m+1)β)`.
* Sizes. Each function is at most `w_m` in absolute value: a sine or a cosine is at most `1`,
  a derivative at most the frequency or its square, a quotient at most twice its number of
  terms. So the natural weight `u w_m` serves the distance and, because `u ≥ 1`, the size.
* Numbers. Every number of the layout is within `(2M+3)² 2^63`, which is the bias, of the
  bias, for every literal. So it is at most twice the bias, with no hypothesis on the words.
* Node words. The stored sine and cosine of the frequency `1` are the two words of the node
  without their offsets, so the tolerance `2⁻⁶²` at the frequency `1` is the statement
  `NodeWords`.

At a node of a mesh with sound words the hypothesis holds with `u = 1` for every `F`.

## Main results

* `abs_cosModeDeriv2_le`, `abs_originQuotientMode_le`, `abs_oddCosineQuotient_le` (all `m`,
  `M`, `β`): the sizes of three functions of column `0`.
* `modesNear_of_abs_sub_le` (all families): a record `ModesNear` from a distance in units of
  the tolerance and a size.
* `modesNear_betaCoefSinE`, `modesNear_betaCoefDCosE`, `modesNear_betaCoefDDSinE`,
  `modesNear_betaCoefQE`, `modesNear_betaCoefDE`, `modesNear_betaCoefCosO`,
  `modesNear_betaCoefDSinNegO`, `modesNear_betaCoefDDCosNegO`, `modesNear_betaCoefQO`,
  `modesNear_betaCoefDCO` (every mesh parameter, literal and node, every `β` at which the
  stored modes up to the frequency `2M + 3` are within `u 2⁻⁶²`, `u ≥ 1`; the quotients ask
  for `M < 2^14`): the ten records on the rows `m ≤ M`.
* `RowKernel.laterCoef_zero` to `RowKernel.laterCoef_four`, `RowKernel.firstCoef_zero` to
  `RowKernel.firstCoef_four` (every record, every node): the numbers of the program at a node
  under each of the five transforms are the numbers `betaCoefSinE` to `betaCoefDE` and
  `betaCoefCosO` to `betaCoefDCO` of the stored odd layout. The records and the sizes below
  rewrite with them first.
* `RowKernel.modesNear_laterCoef`, `RowKernel.modesNear_firstCoef` (every record with
  `M < 2^14`, every node): the records of the numbers `laterCoef a t`, `firstCoef a t` of the
  program for the five transforms.
* `le_two_mul_betaBiasE`, `RowKernel.laterCoef_le`, `RowKernel.firstCoef_le` (every record with
  `M < 2^14`, every node, every literal): the numbers of the rows `m ≤ M` are at most twice
  the bias.
* `betaModesOf_one_one`, `betaModesOf_zero_one`, `abs_sin_sub_sinWord_le`,
  `abs_cos_sub_cosWord_le`, `nodeWords_of_abs_betaModesOf_sub_le` (every record of the even
  program, every node, every `β`): the two node words from the stored modes of the frequency
  `1`.
* `WordsSoundAt` (structure), `wordsSoundAt_of_forall_le` (every mesh
  parameter, literal, node, angle, frequency bound and tolerance): the one hypothesis about
  the words of a node.
* `RowKernel.nodeWords_of_wordsSoundAt` (every record, every node with sound words at an
  angle): the two words of the node are node words.
* `wordsSoundAt_betaNode` (every mesh `N > 0` with `WordsSound`, every node index): the words
  of a mesh are sound at its nodes, with `u = 1`.

## Relations

The distances are `abs_evenMode_sub_betaCoefSinE_le` to
`abs_oddCosineQuotient_sub_betaCoefDCO_le` (`StageModes.lean`). The sizes of the other seven
functions are `InverseResidual.abs_evenMode_le`, `abs_evenModeDeriv_le`,
`abs_evenModeDeriv2_le`, `abs_evenModeQuot_le`, `abs_pressModeDeriv_le`
(`Exact/InverseResidual/OperatorStageEntries.lean`), `Determinant.abs_pressModeQuot_le`
(`Determinant/ResidualStageBounds.lean`) and `Real.abs_cos_le_one`; the size of
`oddCosineQuotient` is `InverseResidual.abs_cosQuotMode_le` for the same form of the modes.
The natural weights of the two families under the transform `t` for the tolerance `u` are
`laterWeight u t`, `firstWeight M u t` (`StageWeights.lean`), made of
`InverseResidual.stageWOne`, `stageWDeriv`, `stageWDeriv2`, `stageWOdd`
(`Exact/InverseResidual/OperatorStageChecks.lean`) with their casts
(`OperatorStageCaps.lean`). The numbers of the program are `RowKernel.laterCoef`,
`RowKernel.firstCoef` (`RowPrograms.lean`), a choice by the transform among the numbers
`EigenResidual.betaCoefSinE` to `betaCoefDCO` of the layout
(`ExactCert/EigenResidual/BetaCoefficients.lean`). The sizes of the numbers are
`EigenResidual.natAbs_betaCoefSinE_sub_le` to `natAbs_betaCoefDCO_sub_le`
(`ExactCert/EigenResidual/BetaBounds.lean`). The node words are
`InverseResidual.nodeWords_of_abs_sub_le` (`Exact/InverseResidual/OperatorLeafNear.lean`);
`FiniteRank.abs_sin_sub_sinWord`, `abs_cos_sub_cosWord` are the case of a mesh node. The
records are the hypotheses `hw`, `hE`, `hO`, `hcE`, `hcO` of
`RowKernel.stageRowFrom_colsNear_of_checks` (`StageFits.lean`). The even program has the records
of four of the later families at a mesh node, `InverseResidual.modesNear_evenMode` to
`modesNear_evenModeQuot` (`OperatorStageModes.lean`), with the weights `stageWOne`,
`stageWDeriv`, `stageWDeriv2`, `stageWDeriv`, which are `laterWeight 1 t` at each row.

## What stays open

That the words of a literal at a node off a mesh satisfy `WordsSoundAt` is not proved here.
The weight `2M + 4` of the quotient by `sin β` of column `0` is not the smallest one.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open Finset
open PDE.Analysis (abs_sum_range_le_mul)
open PDE.Analysis.TrigPoly2 (trigModes oddCosineQuotient_eq_divCosModes)
open CAS.Analysis (oddCosineQuotient)
open NavierStokes.SpectralProfile (betaModesOf betaWord)
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (cosMode cosModeDeriv sinWord cosWord WordsSound)
open NavierStokes.Nonuniqueness.Determinant (cosModeDeriv2 pressModeQuot abs_pressModeQuot_le
  NodeWords betaNode)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv evenModeDeriv2 evenModeQuot)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefSinE betaCoefDCosE
  betaCoefDDSinE betaCoefQE betaCoefDE betaCoefCosO betaCoefDSinNegO betaCoefDDCosNegO
  betaCoefQO betaCoefDCO originQuotientMode natAbs_betaCoefSinE_sub_le
  natAbs_betaCoefDCosE_sub_le natAbs_betaCoefDDSinE_sub_le natAbs_betaCoefQE_sub_le
  natAbs_betaCoefDE_sub_le natAbs_betaCoefCosO_sub_le natAbs_betaCoefDSinNegO_sub_le
  natAbs_betaCoefDDCosNegO_sub_le natAbs_betaCoefQO_sub_le natAbs_betaCoefDCO_sub_le)
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows)

/-! ### The sizes of three functions of column `0` -/

/-- `|-(2m+1)² cos ((2m+1)β)| ≤ (2m+1)²`, for every `m` and `β`. -/
theorem abs_cosModeDeriv2_le (m : ℕ) (β : ℝ) : |cosModeDeriv2 m β| ≤ (2 * (m : ℝ) + 1) ^ 2 := by
  unfold cosModeDeriv2
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- The quotient `(cos ((2m+1)β) - cos ((2M+3)β)) / sin β`, a sum of `M + 1 - m` sines with the
factor `2`, is at most `2 (M + 1 - m)` in absolute value, for every `M`, `m` and `β`. -/
theorem abs_originQuotientMode_le (M m : ℕ) (β : ℝ) :
    |originQuotientMode M m β| ≤ ((M + 1 - m : ℕ) : ℝ) * 2 := by
  unfold originQuotientMode
  refine abs_sum_range_le_mul (M + 1 - m) fun i ↦ ?_
  rw [abs_mul, abs_two]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)

/-- The quotient `cos ((2m+1)β) / cos β`, as the cosine polynomial `oddCosineQuotient`, is at
most `2m + 1` in absolute value, for every `m` and `β`. It is the same form of the exact modes
as `EvenResidual.cosQuotMode`, whose size is `InverseResidual.abs_cosQuotMode_le`. -/
theorem abs_oddCosineQuotient_le (m : ℕ) (β : ℝ) : |oddCosineQuotient m β| ≤ 2 * (m : ℝ) + 1 := by
  rw [oddCosineQuotient_eq_divCosModes, ← cosQuotMode_eq_divCosModes]
  exact abs_cosQuotMode_le m β

/-! ### A record from a distance and a size -/

/-- **A family with words and weights from a distance in units of a tolerance and a size.**
Let `u ≥ 1`, and let the natural weights `W m` be `u w_m` for real numbers `w_m`. If on the
rows `m < rows` the mode `κ_m(β)` is within `w_m u 2⁻⁶²` of its number less the bias over
`2^62` and at most `w_m` in absolute value, then the family has the numbers `coef` at the bias
`α` with the weights `W` (`ModesNear`). For all families, numbers and weights. -/
theorem modesNear_of_abs_sub_le {rows : ℕ} {κ : ℕ → ℝ → ℝ} {β : ℝ} {coef : ℕ → ℕ} {α u : ℕ}
    {w : ℕ → ℝ} {W : ℕ → ℕ} (hu : 1 ≤ u) (hW : ∀ m < rows, ((W m : ℕ) : ℝ) = u * w m)
    (hnear : ∀ m < rows, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ w m * ((u : ℝ) / 2 ^ 62))
    (hsize : ∀ m < rows, |κ m β| ≤ w m) : ModesNear rows κ β coef α W where
  near := fun m hm ↦ (hnear m hm).trans_eq (by rw [hW m hm]; ring)
  size := fun m hm ↦ by
    have h0 : 0 ≤ w m := (abs_nonneg _).trans (hsize m hm)
    have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
    rw [hW m hm]
    exact (hsize m hm).trans (le_mul_of_one_le_left h0 h1)

/-! ### The ten records -/

section Families

variable {N M lit a u : ℕ} {β : ℝ}

/-- **The later family, value.** If `u ≥ 1` and the stored modes of the node `a` are within
`u 2⁻⁶²` of the exact modes at `β` for the frequencies up to `2M + 3`, then the family
`sin ((2m+2)β)` has the numbers `betaCoefSinE` and the weights `laterWeight u 0` on the rows
`m ≤ M`. For every mesh parameter, literal and node. -/
theorem modesNear_betaCoefSinE (hu : 1 ≤ u)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) evenMode β (betaCoefSinE N M lit a) (betaBiasE M) (laterWeight u 0) :=
  modesNear_of_abs_sub_le hu (w := fun _ ↦ 1)
    (fun m _ ↦ by
      rw [show laterWeight u 0 m = u * stageWOne m from rfl, Nat.cast_mul, cast_stageWOne])
    (fun m hm ↦ (abs_evenMode_sub_betaCoefSinE_le hmodes (Nat.le_of_lt_add_one hm)).trans_eq
      (one_mul _).symm)
    fun m _ ↦ abs_evenMode_le m β

/-- **The later family, derivative.** Under the same hypotheses the family
`(2m+2) cos ((2m+2)β)` has the numbers `betaCoefDCosE` and the weights `laterWeight u 1` on the
rows `m ≤ M`. For every mesh parameter, literal and node. -/
theorem modesNear_betaCoefDCosE (hu : 1 ≤ u)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) evenModeDeriv β (betaCoefDCosE N M lit a) (betaBiasE M)
      (laterWeight u 1) :=
  modesNear_of_abs_sub_le hu (w := fun m ↦ 2 * (m : ℝ) + 2)
    (fun m _ ↦ by
      rw [show laterWeight u 1 m = u * stageWDeriv m from rfl, Nat.cast_mul, cast_stageWDeriv])
    (fun m hm ↦ abs_evenModeDeriv_sub_betaCoefDCosE_le hmodes (Nat.le_of_lt_add_one hm))
    fun m _ ↦ abs_evenModeDeriv_le m β

/-- **The later family, second derivative.** Under the same hypotheses the family
`-(2m+2)² sin ((2m+2)β)` has the numbers `betaCoefDDSinE` and the weights `laterWeight u 2` on
the rows `m ≤ M`. For every mesh parameter, literal and node. -/
theorem modesNear_betaCoefDDSinE (hu : 1 ≤ u)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) evenModeDeriv2 β (betaCoefDDSinE N M lit a) (betaBiasE M)
      (laterWeight u 2) :=
  modesNear_of_abs_sub_le hu (w := fun m ↦ (2 * (m : ℝ) + 2) ^ 2)
    (fun m _ ↦ by
      rw [show laterWeight u 2 m = u * stageWDeriv2 m from rfl, Nat.cast_mul,
        cast_stageWDeriv2])
    (fun m hm ↦ abs_evenModeDeriv2_sub_betaCoefDDSinE_le hmodes (Nat.le_of_lt_add_one hm))
    fun m _ ↦ abs_evenModeDeriv2_le m β

/-- **The later family, quotient by `sin β`.** Under the same hypotheses and for `M < 2^14`
the family `2 ∑_{i ≤ m} cos ((2i+1)β)` has the numbers `betaCoefQE` and the weights
`laterWeight u 3` on the rows `m ≤ M`. For every mesh parameter, literal and node. -/
theorem modesNear_betaCoefQE (hu : 1 ≤ u) (hM : M < 2 ^ 14)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) evenModeQuot β (betaCoefQE N M lit a) (betaBiasE M) (laterWeight u 3) :=
  modesNear_of_abs_sub_le hu (w := fun m ↦ 2 * (m : ℝ) + 2)
    (fun m _ ↦ by
      rw [show laterWeight u 3 m = u * stageWDeriv m from rfl, Nat.cast_mul, cast_stageWDeriv])
    (fun m hm ↦ abs_evenModeQuot_sub_betaCoefQE_le hmodes hM (Nat.le_of_lt_add_one hm))
    fun m _ ↦ abs_evenModeQuot_le m β

/-- **The later family, quotient by `cos β`.** Under the same hypotheses and for `M < 2^14`
the family `2 ∑_{k ≤ m} (-1)^(m-k) sin ((2k+1)β)` has the numbers `betaCoefDE` and the weights
`laterWeight u 4` on the rows `m ≤ M`. For every mesh parameter, literal and node. -/
theorem modesNear_betaCoefDE (hu : 1 ≤ u) (hM : M < 2 ^ 14)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) pressModeQuot β (betaCoefDE N M lit a) (betaBiasE M) (laterWeight u 4) :=
  modesNear_of_abs_sub_le hu (w := fun m ↦ 2 * (m : ℝ) + 2)
    (fun m _ ↦ by
      rw [show laterWeight u 4 m = u * stageWDeriv m from rfl, Nat.cast_mul, cast_stageWDeriv])
    (fun m hm ↦ abs_pressModeQuot_sub_betaCoefDE_le hmodes hM (Nat.le_of_lt_add_one hm))
    fun m _ ↦ abs_pressModeQuot_le m β

/-- **The first family, value.** If `u ≥ 1` and the stored modes of the node `a` are within
`u 2⁻⁶²` of the exact modes at `β` for the frequencies up to `2M + 3`, then the family
`cos ((2m+1)β)` has the numbers `betaCoefCosO` and the weights `firstWeight M u 0` on the rows
`m ≤ M`. For every mesh parameter, literal and node. -/
theorem modesNear_betaCoefCosO (hu : 1 ≤ u)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) cosMode β (betaCoefCosO N M lit a) (betaBiasE M) (firstWeight M u 0) :=
  modesNear_of_abs_sub_le hu (w := fun _ ↦ 1)
    (fun m _ ↦ by
      rw [show firstWeight M u 0 m = u * stageWOne m from rfl, Nat.cast_mul, cast_stageWOne])
    (fun m hm ↦ (abs_cosMode_sub_betaCoefCosO_le hmodes (Nat.le_of_lt_add_one hm)).trans_eq
      (one_mul _).symm)
    fun _ _ ↦ Real.abs_cos_le_one _

/-- **The first family, derivative.** Under the same hypotheses the family
`-(2m+1) sin ((2m+1)β)` has the numbers `betaCoefDSinNegO` and the weights `firstWeight M u 1`
on the rows `m ≤ M`. For every mesh parameter, literal and node. Its size is
`InverseResidual.abs_pressModeDeriv_le`, for the same function under the name
`EvenResidual.pressModeDeriv`. -/
theorem modesNear_betaCoefDSinNegO (hu : 1 ≤ u)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) cosModeDeriv β (betaCoefDSinNegO N M lit a) (betaBiasE M)
      (firstWeight M u 1) :=
  modesNear_of_abs_sub_le hu (w := fun m ↦ 2 * (m : ℝ) + 1)
    (fun m _ ↦ by
      rw [show firstWeight M u 1 m = u * stageWOdd m from rfl, Nat.cast_mul, cast_stageWOdd])
    (fun m hm ↦ abs_cosModeDeriv_sub_betaCoefDSinNegO_le hmodes (Nat.le_of_lt_add_one hm))
    fun m _ ↦ abs_pressModeDeriv_le m β

/-- **The first family, second derivative.** Under the same hypotheses the family
`-(2m+1)² cos ((2m+1)β)` has the numbers `betaCoefDDCosNegO` and the weights
`firstWeight M u 2` on the rows `m ≤ M`. For every mesh parameter, literal and node. -/
theorem modesNear_betaCoefDDCosNegO (hu : 1 ≤ u)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) cosModeDeriv2 β (betaCoefDDCosNegO N M lit a) (betaBiasE M)
      (firstWeight M u 2) :=
  modesNear_of_abs_sub_le hu (w := fun m ↦ (2 * (m : ℝ) + 1) ^ 2)
    (fun m _ ↦ by
      rw [show firstWeight M u 2 m = u * stageWOdd m ^ 2 from rfl, Nat.cast_mul, Nat.cast_pow,
        cast_stageWOdd])
    (fun m hm ↦ abs_cosModeDeriv2_sub_betaCoefDDCosNegO_le hmodes (Nat.le_of_lt_add_one hm))
    fun m _ ↦ abs_cosModeDeriv2_le m β

/-- **The first family, quotient by `sin β`.** Under the same hypotheses and for `M < 2^14`
the family `originQuotientMode M`, which extends `(cos ((2m+1)β) - cos ((2M+3)β)) / sin β`,
has the numbers `betaCoefQO` and the weights `firstWeight M u 3`, the constant `u (2M + 4)`, on
the rows `m ≤ M`. For every mesh parameter, literal and node. -/
theorem modesNear_betaCoefQO (hu : 1 ≤ u) (hM : M < 2 ^ 14)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) (originQuotientMode M) β (betaCoefQO N M lit a) (betaBiasE M)
      (firstWeight M u 3) :=
  modesNear_of_abs_sub_le hu (w := fun _ ↦ 2 * (M : ℝ) + 4)
    (fun m _ ↦ by
      rw [show firstWeight M u 3 m = u * (2 * M + 4) from rfl]
      push_cast
      ring)
    (fun m hm ↦ abs_originQuotientMode_sub_betaCoefQO_le hmodes hM (Nat.le_of_lt_add_one hm))
    fun m _ ↦ by
      have h : ((M + 1 - m : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      rw [Nat.cast_add, Nat.cast_one] at h
      have h2 : ((M + 1 - m : ℕ) : ℝ) * 2 ≤ 2 * (M : ℝ) + 4 := by linarith
      exact (abs_originQuotientMode_le M m β).trans h2

/-- **The first family, quotient by `cos β`.** Under the same hypotheses and for `M < 2^14`
the family `oddCosineQuotient`, which extends `cos ((2m+1)β) / cos β`, has the numbers
`betaCoefDCO` and the weights `firstWeight M u 4` on the rows `m ≤ M`. For every mesh
parameter, literal and node. -/
theorem modesNear_betaCoefDCO (hu : 1 ≤ u) (hM : M < 2 ^ 14)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3,
      |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ModesNear (M + 1) oddCosineQuotient β (betaCoefDCO N M lit a) (betaBiasE M)
      (firstWeight M u 4) :=
  modesNear_of_abs_sub_le hu (w := fun m ↦ 2 * (m : ℝ) + 1)
    (fun m _ ↦ by
      rw [show firstWeight M u 4 m = u * stageWOdd m from rfl, Nat.cast_mul, cast_stageWOdd])
    (fun m hm ↦ abs_oddCosineQuotient_sub_betaCoefDCO_le hmodes hM (Nat.le_of_lt_add_one hm))
    fun m _ ↦ abs_oddCosineQuotient_le m β

end Families

/-! ### The sizes of the numbers -/

/-- **A number within the bias of the bias is at most twice the bias.** The numbers of the
stored odd layout are within `(2M+3)² 2^63` of their bias `betaBiasE M`, which is this number;
so each is at most `2 betaBiasE M`. For every natural number `c` with that bound. -/
theorem le_two_mul_betaBiasE {M c : ℕ}
    (h : ((c : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63) : c ≤ 2 * betaBiasE M := by
  have hb : (2 * M + 3) ^ 2 * 2 ^ 63 = betaBiasE M := Nat.mul_comm _ _
  rw [hb] at h
  omega

/-! ### The two words of a node -/

/-- The stored sine of the frequency `1` at the node `a` is the word `sinWord` of the node
without its offset `2^63`, over `2^62`. For every mesh parameter, literal and node. -/
theorem betaModesOf_one_one (N lit a : ℕ) :
    betaModesOf N lit a 1 1 = (((sinWord N lit a : ℤ) - 2 ^ 63 : ℤ) : ℝ) / 2 ^ 62 := by
  have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  have e : betaWord N lit ((1 : Fin 2) : ℕ) 1 a = sinWord N lit a := by
    rw [betaWord, sinWord, Nat.one_mul, h1]
  change ((betaWord N lit ((1 : Fin 2) : ℕ) 1 a : ℝ) - 2 ^ 63) / 2 ^ 62 = _
  rw [e]
  push_cast
  ring

/-- The stored cosine of the frequency `1` at the node `a` is the word `cosWord` of the node
without its offset `2^63`, over `2^62`. For every mesh parameter, literal and node. -/
theorem betaModesOf_zero_one (N lit a : ℕ) :
    betaModesOf N lit a 0 1 = (((cosWord N lit a : ℤ) - 2 ^ 63 : ℤ) : ℝ) / 2 ^ 62 := by
  have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have e : betaWord N lit ((0 : Fin 2) : ℕ) 1 a = cosWord N lit a := by
    rw [betaWord, cosWord, Nat.one_mul, h0, Nat.add_zero]
  change ((betaWord N lit ((0 : Fin 2) : ℕ) 1 a : ℝ) - 2 ^ 63) / 2 ^ 62 = _
  rw [e]
  push_cast
  ring

/-- **The sine of an angle from the word of a node.** If the stored sine of the frequency `1`
at the node `a` is within `ε` of `sin β`, then `sin β` is within `ε` of the word `sinWord`
without its offset `2^63`, over `2^62`. For every mesh parameter, literal, node and angle;
`FiniteRank.abs_sin_sub_sinWord` is the case of a node of a mesh with sound words. -/
theorem abs_sin_sub_sinWord_le {N lit a : ℕ} {β ε : ℝ}
    (h : |betaModesOf N lit a 1 1 - trigModes β 1 1| ≤ ε) :
    |Real.sin β - (((sinWord N lit a : ℤ) - 2 ^ 63 : ℤ) : ℝ) / 2 ^ 62| ≤ ε := by
  have hs : trigModes β 1 1 = Real.sin β := by
    change Real.sin (((1 : ℕ) : ℝ) * β) = Real.sin β
    rw [Nat.cast_one, one_mul]
  rw [betaModesOf_one_one, hs, abs_sub_comm] at h
  exact h

/-- **The cosine of an angle from the word of a node.** If the stored cosine of the frequency
`1` at the node `a` is within `ε` of `cos β`, then `cos β` is within `ε` of the word `cosWord`
without its offset `2^63`, over `2^62`. For every mesh parameter, literal, node and angle;
`FiniteRank.abs_cos_sub_cosWord` is the case of a node of a mesh with sound words. -/
theorem abs_cos_sub_cosWord_le {N lit a : ℕ} {β ε : ℝ}
    (h : |betaModesOf N lit a 0 1 - trigModes β 0 1| ≤ ε) :
    |Real.cos β - (((cosWord N lit a : ℤ) - 2 ^ 63 : ℤ) : ℝ) / 2 ^ 62| ≤ ε := by
  have hc : trigModes β 0 1 = Real.cos β := by
    change Real.cos (((1 : ℕ) : ℝ) * β) = Real.cos β
    rw [Nat.cast_one, one_mul]
  rw [betaModesOf_zero_one, hc, abs_sub_comm] at h
  exact h

/-- **The two words of a node are node words.** For a record of the even program, a node `a`
and an angle `β`: if the stored sine and cosine of the frequency `1` at the node are within
`2⁻⁶²` of `sin β` and `cos β`, then the signed words `K.sinB a`, `K.cosB a` are node words of
`β`. For every record, node and angle. -/
theorem nodeWords_of_abs_betaModesOf_sub_le (K : OperatorKernel) {a : ℕ} {β : ℝ}
    (hs : |betaModesOf K.N K.lit a 1 1 - trigModes β 1 1| ≤ 1 / 2 ^ 62)
    (hc : |betaModesOf K.N K.lit a 0 1 - trigModes β 0 1| ≤ 1 / 2 ^ 62) :
    NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β) :=
  nodeWords_of_abs_sub_le (abs_sin_sub_sinWord_le hs) (abs_cos_sub_cosWord_le hc)

/-! ### One hypothesis about the words of a node -/

/-- **The words of a node are sound at an angle.** The stored cosines and sines of the node
`a` of the literal `lit`, read at the reduced indices of the mesh parameter `N`, stand for the
angle `β`: within `u` units of `2⁻⁶²` for the frequencies up to `F`, within one unit at the
frequency `1`, and `u ≥ 1`. The first field gives the records of the mode families with weights
proportional to `u`, the second one the two node words. -/
structure WordsSoundAt (N lit a : ℕ) (β : ℝ) (F u : ℕ) : Prop where
  /-- The stored modes of the frequencies up to `F` are within `u 2⁻⁶²` of the exact ones. -/
  modes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62
  /-- The stored cosine and sine of the frequency `1` are within `2⁻⁶²` of `cos β`, `sin β`. -/
  one : ∀ i : Fin 2, |betaModesOf N lit a i 1 - trigModes β i 1| ≤ 1 / 2 ^ 62
  /-- The tolerance is at least one unit of `2⁻⁶²`. -/
  one_le : 1 ≤ u

/-- **Words within one unit are sound at the angle.** If the stored modes of the node `a` are
within `2⁻⁶²` of the exact modes at `β` for the frequencies up to `F ≥ 1`, the words of the
node are sound at `β` with the tolerance `u = 1`. For every mesh parameter, literal, node and
angle. -/
theorem wordsSoundAt_of_forall_le {N lit a F : ℕ} {β : ℝ} (hF : 1 ≤ F)
    (h : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ 1 / 2 ^ 62) :
    WordsSoundAt N lit a β F 1 where
  modes := fun i k hk ↦ (h i k hk).trans_eq (by rw [Nat.cast_one])
  one := fun i ↦ h i 1 hF
  one_le := le_rfl

/-- **The words of a node of a mesh with sound words are sound at the angle of the node.** For
a mesh `N > 0` whose literal has sound words (`WordsSound`), every node index `a`, also past
`N`, and every `F`: the words of the node `a` are sound at `betaNode N a = a π / (2N)` up to
the frequency `F`, with the tolerance `u = 1`. -/
theorem wordsSoundAt_betaNode {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a F : ℕ) :
    WordsSoundAt N lit a (betaNode N a) F 1 where
  modes := fun i k _ ↦ (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a i k).trans_eq
    (by rw [Nat.cast_one])
  one := fun i ↦ abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a i 1
  one_le := le_rfl

namespace RowKernel

variable (K : RowKernel)

/-! ### The numbers of a program at a node, by transform -/

/-- The numbers of the family of the columns `l ≥ 1` at the node `a` under the transform `0`. -/
theorem laterCoef_zero (a : ℕ) :
    K.laterCoef a 0 = betaCoefSinE K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.laterCoef, Nat.beq_refl, Bool.cond_true]

/-- The numbers of the family of the columns `l ≥ 1` at the node `a` under the transform `1`. -/
theorem laterCoef_one (a : ℕ) :
    K.laterCoef a 1 = betaCoefDCosE K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.laterCoef, show Nat.beq 1 0 = false from rfl, Nat.beq_refl, Bool.cond_true,
    Bool.cond_false]

/-- The numbers of the family of the columns `l ≥ 1` at the node `a` under the transform `2`. -/
theorem laterCoef_two (a : ℕ) :
    K.laterCoef a 2 = betaCoefDDSinE K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.laterCoef, show Nat.beq 2 0 = false from rfl,
    show Nat.beq 2 1 = false from rfl, Nat.beq_refl, Bool.cond_true, Bool.cond_false]

/-- The numbers of the family of the columns `l ≥ 1` at the node `a` under the transform `3`. -/
theorem laterCoef_three (a : ℕ) :
    K.laterCoef a 3 = betaCoefQE K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.laterCoef, show Nat.beq 3 0 = false from rfl,
    show Nat.beq 3 1 = false from rfl, show Nat.beq 3 2 = false from rfl, Nat.beq_refl,
    Bool.cond_true, Bool.cond_false]

/-- The numbers of the family of the columns `l ≥ 1` at the node `a` under the transform `4`. -/
theorem laterCoef_four (a : ℕ) :
    K.laterCoef a 4 = betaCoefDE K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.laterCoef, show Nat.beq 4 0 = false from rfl,
    show Nat.beq 4 1 = false from rfl, show Nat.beq 4 2 = false from rfl,
    show Nat.beq 4 3 = false from rfl, Bool.cond_false]

/-- The numbers of the family of column `0` at the node `a` under the transform `0`. -/
theorem firstCoef_zero (a : ℕ) :
    K.firstCoef a 0 = betaCoefCosO K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.firstCoef, Nat.beq_refl, Bool.cond_true]

/-- The numbers of the family of column `0` at the node `a` under the transform `1`. -/
theorem firstCoef_one (a : ℕ) :
    K.firstCoef a 1 = betaCoefDSinNegO K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.firstCoef, show Nat.beq 1 0 = false from rfl, Nat.beq_refl, Bool.cond_true,
    Bool.cond_false]

/-- The numbers of the family of column `0` at the node `a` under the transform `2`. -/
theorem firstCoef_two (a : ℕ) :
    K.firstCoef a 2 = betaCoefDDCosNegO K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.firstCoef, show Nat.beq 2 0 = false from rfl,
    show Nat.beq 2 1 = false from rfl, Nat.beq_refl, Bool.cond_true, Bool.cond_false]

/-- The numbers of the family of column `0` at the node `a` under the transform `3`. -/
theorem firstCoef_three (a : ℕ) :
    K.firstCoef a 3 = betaCoefQO K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.firstCoef, show Nat.beq 3 0 = false from rfl,
    show Nat.beq 3 1 = false from rfl, show Nat.beq 3 2 = false from rfl, Nat.beq_refl,
    Bool.cond_true, Bool.cond_false]

/-- The numbers of the family of column `0` at the node `a` under the transform `4`. -/
theorem firstCoef_four (a : ℕ) :
    K.firstCoef a 4 = betaCoefDCO K.base.N K.base.M K.base.lit a := by
  simp only [RowKernel.firstCoef, show Nat.beq 4 0 = false from rfl,
    show Nat.beq 4 1 = false from rfl, show Nat.beq 4 2 = false from rfl,
    show Nat.beq 4 3 = false from rfl, Bool.cond_false]

/-! ### The records and the sizes of the numbers of a program at a node -/

/-- **The numbers of the later family of a program at a node have their records.** For a
record with `M < 2^14`, a node `a`, an angle `β` and a tolerance `u ≥ 1`: if the stored modes
of the node are within `u 2⁻⁶²` of the exact modes at `β` for the frequencies up to `2M + 3`,
then for each of the five transforms `t < 5` the family `laterMode (stageKind t)` has the
numbers `K.laterCoef a t` and the weights `laterWeight u t` on the rows `m ≤ M`. This is the
hypothesis `hE` of `stageRowFrom_colsNear_of_checks`. -/
theorem modesNear_laterCoef {a u : ℕ} {β : ℝ} (hu : 1 ≤ u) (hM : K.base.M < 2 ^ 14)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * K.base.M + 3,
      |betaModesOf K.base.N K.base.lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ∀ t < 5, ModesNear (K.base.M + 1) (laterMode (stageKind t)) β (K.laterCoef a t)
      (betaBiasE K.base.M) (laterWeight u t) := fun t ht ↦ by
  interval_cases t
  · rw [K.laterCoef_zero a]
    exact modesNear_betaCoefSinE hu hmodes
  · rw [K.laterCoef_one a]
    exact modesNear_betaCoefDCosE hu hmodes
  · rw [K.laterCoef_two a]
    exact modesNear_betaCoefDDSinE hu hmodes
  · rw [K.laterCoef_three a]
    exact modesNear_betaCoefQE hu hM hmodes
  · rw [K.laterCoef_four a]
    exact modesNear_betaCoefDE hu hM hmodes

/-- **The numbers of the first family of a program at a node have their records.** Under the
hypotheses of `modesNear_laterCoef`, for each of the five transforms `t < 5` the family
`firstMode K.base.M (stageKind t)` has the numbers `K.firstCoef a t` and the weights
`firstWeight K.base.M u t` on the rows `m ≤ M`. This is the hypothesis `hO` of
`stageRowFrom_colsNear_of_checks`. -/
theorem modesNear_firstCoef {a u : ℕ} {β : ℝ} (hu : 1 ≤ u) (hM : K.base.M < 2 ^ 14)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * K.base.M + 3,
      |betaModesOf K.base.N K.base.lit a i k - trigModes β i k| ≤ (u : ℝ) / 2 ^ 62) :
    ∀ t < 5, ModesNear (K.base.M + 1) (firstMode K.base.M (stageKind t)) β (K.firstCoef a t)
      (betaBiasE K.base.M) (firstWeight K.base.M u t) := fun t ht ↦ by
  interval_cases t
  · rw [K.firstCoef_zero a]
    exact modesNear_betaCoefCosO hu hmodes
  · rw [K.firstCoef_one a]
    exact modesNear_betaCoefDSinNegO hu hmodes
  · rw [K.firstCoef_two a]
    exact modesNear_betaCoefDDCosNegO hu hmodes
  · rw [K.firstCoef_three a]
    exact modesNear_betaCoefQO hu hM hmodes
  · rw [K.firstCoef_four a]
    exact modesNear_betaCoefDCO hu hM hmodes

/-- **The numbers of the later family of a program are at most twice the bias.** For a record
with `M < 2^14`, every node `a`, every transform `t < 5` and every row `m ≤ M`:
`K.laterCoef a t m ≤ 2 betaBiasE M`. No hypothesis on the words: the bound holds for every
literal. This gives the hypothesis `hcE` of `stageRowFrom_colsNear_of_checks`. -/
theorem laterCoef_le (a : ℕ) (hM : K.base.M < 2 ^ 14) :
    ∀ t < 5, ∀ m ≤ K.base.M, K.laterCoef a t m ≤ 2 * betaBiasE K.base.M := fun t ht m hm ↦ by
  interval_cases t
  · rw [K.laterCoef_zero a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefSinE_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) m a)
  · rw [K.laterCoef_one a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefDCosE_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) hm a)
  · rw [K.laterCoef_two a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefDDSinE_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) hm a)
  · rw [K.laterCoef_three a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefQE_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) hM hm a)
  · rw [K.laterCoef_four a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefDE_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) hM hm a)

/-- **The numbers of the first family of a program are at most twice the bias.** For a record
with `M < 2^14`, every node `a`, every transform `t < 5` and every row `m ≤ M`:
`K.firstCoef a t m ≤ 2 betaBiasE M`. No hypothesis on the words. This gives the hypothesis
`hcO` of `stageRowFrom_colsNear_of_checks`. -/
theorem firstCoef_le (a : ℕ) (hM : K.base.M < 2 ^ 14) :
    ∀ t < 5, ∀ m ≤ K.base.M, K.firstCoef a t m ≤ 2 * betaBiasE K.base.M := fun t ht m hm ↦ by
  interval_cases t
  · rw [K.firstCoef_zero a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefCosO_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) m a)
  · rw [K.firstCoef_one a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefDSinNegO_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) hm a)
  · rw [K.firstCoef_two a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefDDCosNegO_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) hm
        a)
  · rw [K.firstCoef_three a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefQO_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) hM hm a)
  · rw [K.firstCoef_four a]
    exact le_two_mul_betaBiasE
      (natAbs_betaCoefDCO_sub_le (N := K.base.N) (M := K.base.M) (lit := K.base.lit) hM hm a)

/-! ### The node words at a node with sound words -/

/-- **The two words of a node with sound words are node words**: the hypothesis `hw` of
`stageRowFrom_colsNear_of_checks`. For every record, node, angle, `F` and tolerance. -/
theorem nodeWords_of_wordsSoundAt {a F u : ℕ} {β : ℝ}
    (h : WordsSoundAt K.base.N K.base.lit a β F u) :
    NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β) :=
  nodeWords_of_abs_betaModesOf_sub_le K.base (h.one 1) (h.one 0)

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
