/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ProfileRowsEq
import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeFormBoundsBelow
import Mathlib.Tactic.Ring

/-!
# The mode records of the profile at any angle, from words near up to a frequency

## Motivation

The six first stages of the profile in the row programs of the residuals of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) are sums of data rows against the words of four
families of modes: `sin ((2m+1)β)`, its derivative `(2m+1) cos ((2m+1)β)`, and the transposed
families `3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}` of both. The stages ask of a node the record
`OddPrograms.ProfileModesAt`: each mode is within its weight times `2⁻⁶²` of its word, and at
most its weight. The record is proved at the nodes of a mesh with sound words. The ball rule of
(4.78) runs the programs at angles `β = arctan (r / 22)` that are no nodes of a mesh, with a
literal that holds the words of the frequencies `k < 1404` only. Does the record hold at every
angle whose words are near up to a frequency, with the same weights?

## The idea

Each family reads finitely many words. `sin ((2m+1)β)` reads the sine of the frequency `2m+1`,
its derivative the cosine of the same frequency, and the transposed families at the row `i`
read the rows `i - 1`, `i`, `i + 1`, so frequencies up to `2i + 3`. So the two one-word
bounds of a general angle hold when the stored modes are near up to the frequency that is
read: the sine by the hypothesis itself, the derivative by the bound of the derivative form
for modes near up to a frequency. The four parts of the record and the transposed bounds follow
as at a mesh node, with the same weights `1`, `2m + 1`, `2i + 4` and
`3 (2i+1) + (i+1) (2(i+1)+1) + i (2(i-1)+1)`. On the rows `m < M` the first two families
read frequencies up to `2M - 1`, and on the rows `i < N₁` the transposed ones up to `2N₁ + 1`.
A mesh with sound words has the modes near at every frequency, so the statements at a mesh
node are the cases `β = betaNode N a`.

## Main results

All for every mesh parameter `N`, literal `lit`, node index `a`, real angle `β` and frequency
bound `F` (scope: all).

* `abs_sinMode_sub_le_of_forall_le`, `abs_sinModeDeriv_sub_le_of_forall_le` (stored modes
  within `ε` up to `F`, every row with `2m + 1 ≤ F`): the two one-word bounds.
* `abs_profTransposed_sinMode_sub_le_of_forall_le`,
  `abs_profTransposed_sinModeDeriv_sub_le_of_forall_le` (stored modes within `2⁻⁶²` up to `F`,
  every row with `2i + 3 ≤ F`): the two transposed bounds.
* `modesNear_sinMode_of_forall_le`, `modesNear_sinModeDeriv_of_forall_le` (stored modes within
  `2⁻⁶²` up to `F`, `2M ≤ F + 1`): the records on the rows `m < M` with the weights
  `stageWOne`, `stageWOdd`.
* `modesNear_profTransposed_sinMode_of_forall_le`,
  `modesNear_profTransposed_sinModeDeriv_of_forall_le` (stored modes within `2⁻⁶²` up to `F`,
  `2N₁ + 1 ≤ F`): the records on the rows `i < N₁` with the weights `stageWPolar`,
  `stageWPolarDeriv`.
* `profileModesAt_of_forall_le` (stored modes within `2⁻⁶²` up to `F`, `2N₁ + 1 ≤ F`): the
  record `OddPrograms.ProfileModesAt N₁ N lit a β`; `1401` frequencies for the profile of `700`
  rows.
* Nine `example`s: the statements at a mesh node or for modes near at every frequency are
  cases of the statements above. They are `InverseResidual.abs_sinMode_sub_le`,
  `abs_sinModeDeriv_sub_le` (`NodeModes.lean`), `abs_profTransposed_sinMode_node_sub_le`,
  `abs_profTransposed_sinModeDeriv_node_sub_le` (`OperatorStageNodes.lean`),
  `modesNear_sinMode`, `modesNear_sinModeDeriv`, `modesNear_profTransposed_sinMode`,
  `modesNear_profTransposed_sinModeDeriv` (`OperatorStageModes.lean`) and
  `OddPrograms.profileModesAt_betaNode` (`Exact/OddPrograms/ProfileRowsEq.lean`).

## Relations

`OddPrograms.ProfileModesAt` (`Exact/OddPrograms/ProfileRowsEq.lean`); `ModesNear`
(`Exact/InverseResidual/OperatorStageModes.lean`); `decode_div`, `sinMode_eq_trigModes`,
`sinModeDeriv_eq_derivModes`, `abs_betaModesOf_sub_trigModes_betaNode_le` (`NodeModes.lean`);
`abs_profTransposed_sub_polTransposed_le`, `betaCoefSin_le`, `betaCoefDCos_le`
(`OperatorStageNodes.lean`); the sizes `abs_sinMode_le` to
`abs_profTransposed_sinModeDeriv_le` (`OperatorStageEntries.lean`); the weights and their
casts (`OperatorStageChecks.lean`, `OperatorStageCaps.lean`), which are those of the kernel
checks `opStagePrad_one` to `opStagePsw_odd` (`ExactCert/OperatorRows/StageSumsProfile.lean`);
`SpectralProfile.betaCoefSin_sub`, `betaCoefDCos_sub`
(`Profile/ResidualBetaCoefficients.lean`); the staged
`TrigPoly2.abs_derivModes_one_sub_le_of_le`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/ModeFormBoundsBelow.lean`). The
records of the ten families of a stored odd field at any angle are
`OddPrograms.modesNear_betaCoefSinE` to `modesNear_betaCoefDCO`
(`Exact/OddPrograms/NodeRecords.lean`). The record is used for the literal of a ball node in
`NodeModes.lean` of this folder.

## What stays open

The tolerance of the records is one unit of `2⁻⁶²`; a tolerance of `u` units, as for the
families of the fields, is not written. The statements at a mesh node are not rewritten as
cases here: their modules are not edited.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open PDE.Analysis.TrigPoly2 (trigModes abs_derivModes_one_sub_le_of_le)
open NavierStokes.SpectralProfile (betaModesOf betaBias betaCoefSin betaCoefDCos
  betaCoefSin_sub betaCoefDCos_sub)
open NavierStokes.Nonuniqueness.Determinant (sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddPrograms (ProfileModesAt profileModesAt_betaNode)

variable {N lit a F : ℕ} {β : ℝ}

/-! ### The two one-word bounds, for stored modes near up to a frequency -/

/-- **The odd sine mode from one word, for stored modes near up to a frequency.** If the
stored modes of the node `a` are within `ε` of the exact modes at `β` for the frequencies up
to `F`, then `sin ((2m+1)β)` is within `ε` of `betaCoefSin` without its bias over `2^62`, for
every `M` and every `m` with `2m + 1 ≤ F`. For every mesh parameter, literal, node and
angle. -/
theorem abs_sinMode_sub_le_of_forall_le {ε : ℝ}
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (M : ℕ) {m : ℕ} (hm : 2 * m + 1 ≤ F) :
    |sinMode m β - ((betaCoefSin N M lit a m : ℝ) - betaBias M) / 2 ^ 62| ≤ ε := by
  rw [decode_div (betaCoefSin_sub m a), sinMode_eq_trigModes, abs_sub_comm]
  exact hmodes 1 (2 * m + 1) hm

/-- `InverseResidual.abs_sinMode_sub_le` is the case of stored modes near at every
frequency. -/
example : type_of% @abs_sinMode_sub_le := by
  intro N lit a β ε hmodes M m
  exact abs_sinMode_sub_le_of_forall_le (F := 2 * m + 1) (fun i k _ ↦ hmodes i k) M le_rfl

/-- **The derivative of the odd sine mode from one word, for stored modes near up to a
frequency.** If the stored modes of the node `a` are within `ε` of the exact modes at `β` for
the frequencies up to `F`, then `(2m+1) cos ((2m+1)β)` is within `(2m+1) ε` of `betaCoefDCos`
without its bias over `2^62`, for `m ≤ M` and `2m + 1 ≤ F`. For every mesh parameter, literal,
node and angle. -/
theorem abs_sinModeDeriv_sub_le_of_forall_le {ε : ℝ}
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {M m : ℕ} (hm : m ≤ M) (hF : 2 * m + 1 ≤ F) :
    |sinModeDeriv m β - ((betaCoefDCos N M lit a m : ℝ) - betaBias M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) * ε := by
  have hswap : ∀ (i : Fin 2), ∀ k ≤ F, |trigModes β i k - betaModesOf N lit a i k| ≤ ε :=
    fun i k hk ↦ by
      rw [abs_sub_comm]
      exact hmodes i k hk
  rw [decode_div (betaCoefDCos_sub hm a), sinModeDeriv_eq_derivModes]
  exact (abs_derivModes_one_sub_le_of_le (X := trigModes β) (Y := betaModesOf N lit a) hswap
    hF).trans_eq (by push_cast; ring)

/-- `InverseResidual.abs_sinModeDeriv_sub_le` is the case of stored modes near at every
frequency. -/
example : type_of% @abs_sinModeDeriv_sub_le := by
  intro N lit a β ε hmodes M m hm
  exact abs_sinModeDeriv_sub_le_of_forall_le (F := 2 * m + 1) (fun i k _ ↦ hmodes i k) hm le_rfl

/-! ### The two transposed bounds -/

/-- **The transposed coefficient of `sin ((2m+1)β)` at any angle.** If the stored modes of the
node `a` are within `2⁻⁶²` of the exact modes at `β` for the frequencies up to `F`, then for
`i ≤ N₁` with `2i + 3 ≤ F` the transposed mode of `sinMode` at `β` is within `(2i + 4) 2⁻⁶²`
of the transposed coefficient of `betaCoefSin` less its bias, over `2^62`. The row `i` reads
the rows `i - 1`, `i`, `i + 1`, so frequencies up to `2i + 3`. -/
theorem abs_profTransposed_sinMode_sub_le_of_forall_le {N₁ i : ℕ}
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ 1 / 2 ^ 62)
    (hF : 2 * i + 3 ≤ F) (hi : i ≤ N₁) :
    |profTransposed sinMode i β -
        ((polTransposed (betaCoefSin N N₁ lit a) (betaBias N₁) N₁ i : ℝ) -
          ((2 * N₁ + 4) * betaBias N₁ : ℕ)) / 2 ^ 62| ≤ (2 * (i : ℝ) + 4) / 2 ^ 62 := by
  have key : ∀ m : ℕ, 2 * m + 1 ≤ F →
      |sinMode m β - ((betaCoefSin N N₁ lit a m : ℝ) - betaBias N₁) / 2 ^ 62| ≤ 1 / 2 ^ 62 :=
    fun m hm ↦ abs_sinMode_sub_le_of_forall_le hmodes N₁ hm
  have h : |profTransposed sinMode i β -
      ((polTransposed (betaCoefSin N N₁ lit a) (betaBias N₁) N₁ i : ℝ) -
        ((2 * N₁ + 4) * betaBias N₁ : ℕ)) / 2 ^ 62| ≤
      (3 * (1 : ℝ) + ((i : ℝ) + 1) * 1 + (i : ℝ) * 1) / 2 ^ 62 :=
    abs_profTransposed_sub_polTransposed_le (κ := sinMode) (β := β)
      (c := betaCoefSin N N₁ lit a) (b := betaBias N₁) (ω := fun _ ↦ 1)
      (key i (by omega)) (key (i + 1) (by omega)) (key (i - 1) (by omega))
      (betaCoefSin_le N N₁ lit a (i - 1)) hi
  have e : (3 * (1 : ℝ) + ((i : ℝ) + 1) * 1 + (i : ℝ) * 1) = 2 * (i : ℝ) + 4 := by ring
  rw [← e]
  exact h

/-- `InverseResidual.abs_profTransposed_sinMode_node_sub_le` is the case of a node of a mesh
with sound words. -/
example : type_of% @abs_profTransposed_sinMode_node_sub_le := by
  intro N lit hN hlit a N₁ i hi
  exact abs_profTransposed_sinMode_sub_le_of_forall_le (F := 2 * i + 3)
    (fun j k _ ↦ abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a j k) le_rfl hi

/-- **The transposed coefficient of `(2m+1) cos ((2m+1)β)` at any angle.** If the stored modes
of the node `a` are within `2⁻⁶²` of the exact modes at `β` for the frequencies up to `F`,
then for `i < N₁` with `2i + 3 ≤ F` the transposed mode of `sinModeDeriv` at `β` is within
`(3 (2i+1) + (i+1) (2(i+1)+1) + i (2(i-1)+1)) 2⁻⁶²` of the transposed coefficient of
`betaCoefDCos` less its bias, over `2^62` (`i - 1` is `0` for `i = 0`). -/
theorem abs_profTransposed_sinModeDeriv_sub_le_of_forall_le {N₁ i : ℕ}
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ 1 / 2 ^ 62)
    (hF : 2 * i + 3 ≤ F) (hi : i < N₁) :
    |profTransposed sinModeDeriv i β -
        ((polTransposed (betaCoefDCos N N₁ lit a) (betaBias N₁) N₁ i : ℝ) -
          ((2 * N₁ + 4) * betaBias N₁ : ℕ)) / 2 ^ 62| ≤
      (3 * (2 * (i : ℝ) + 1) + ((i : ℝ) + 1) * (2 * ((i + 1 : ℕ) : ℝ) + 1) +
        (i : ℝ) * (2 * ((i - 1 : ℕ) : ℝ) + 1)) / 2 ^ 62 := by
  have key : ∀ m : ℕ, m ≤ N₁ → 2 * m + 1 ≤ F →
      |sinModeDeriv m β - ((betaCoefDCos N N₁ lit a m : ℝ) - betaBias N₁) / 2 ^ 62| ≤
        (2 * (m : ℝ) + 1) / 2 ^ 62 := fun m hm hmF ↦
    (abs_sinModeDeriv_sub_le_of_forall_le hmodes hm hmF).trans_eq (mul_one_div _ _)
  exact abs_profTransposed_sub_polTransposed_le (κ := sinModeDeriv) (β := β)
    (c := betaCoefDCos N N₁ lit a) (b := betaBias N₁) (ω := fun m ↦ 2 * (m : ℝ) + 1)
    (key i (by omega) (by omega)) (key (i + 1) (by omega) (by omega))
    (key (i - 1) (by omega) (by omega)) (betaCoefDCos_le N lit a (show i - 1 ≤ N₁ by omega))
    hi.le

/-- `InverseResidual.abs_profTransposed_sinModeDeriv_node_sub_le` is the case of a node of a
mesh with sound words. -/
example : type_of% @abs_profTransposed_sinModeDeriv_node_sub_le := by
  intro N lit hN hlit a N₁ i hi
  exact abs_profTransposed_sinModeDeriv_sub_le_of_forall_le (F := 2 * i + 3)
    (fun j k _ ↦ abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a j k) le_rfl hi

/-! ### The four records -/

/-- **The family `sin ((2m+1)β)` of a profile at any angle**, on the rows `m < M`: words
`betaCoefSin`, weight `1`. For every mesh parameter, literal and node whose stored modes are
within `2⁻⁶²` of the exact modes at `β` for the frequencies up to `F`, with `2M ≤ F + 1`: the
rows read the sines of the frequencies up to `2M - 1`. -/
theorem modesNear_sinMode_of_forall_le {M : ℕ} (hF : 2 * M ≤ F + 1)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ 1 / 2 ^ 62) :
    ModesNear M sinMode β (betaCoefSin N M lit a) (betaBias M) stageWOne where
  near := fun m hm ↦ by
    have h : 2 * m + 1 ≤ F := by omega
    rw [cast_stageWOne]
    exact abs_sinMode_sub_le_of_forall_le hmodes M h
  size := fun m _ ↦ by
    rw [cast_stageWOne]
    exact abs_sinMode_le m β

/-- `InverseResidual.modesNear_sinMode` is the case of a node of a mesh with sound words. -/
example : type_of% @modesNear_sinMode := by
  intro N lit hN hlit a M
  exact modesNear_sinMode_of_forall_le (F := 2 * M) (Nat.le_add_right _ 1)
    fun i k _ ↦ abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a i k

/-- **The family `(2m+1) cos ((2m+1)β)` of a profile at any angle**, on the rows `m < M`:
words `betaCoefDCos`, weight `2m + 1`. For every mesh parameter, literal and node whose stored
modes are within `2⁻⁶²` of the exact modes at `β` for the frequencies up to `F`, with
`2M ≤ F + 1`. -/
theorem modesNear_sinModeDeriv_of_forall_le {M : ℕ} (hF : 2 * M ≤ F + 1)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ 1 / 2 ^ 62) :
    ModesNear M sinModeDeriv β (betaCoefDCos N M lit a) (betaBias M) stageWOdd where
  near := fun m hm ↦ by
    have h : 2 * m + 1 ≤ F := by omega
    rw [cast_stageWOdd]
    exact (abs_sinModeDeriv_sub_le_of_forall_le hmodes hm.le h).trans_eq (mul_one_div _ _)
  size := fun m _ ↦ by
    rw [cast_stageWOdd]
    exact abs_sinModeDeriv_le m β

/-- `InverseResidual.modesNear_sinModeDeriv` is the case of a node of a mesh with sound
words. -/
example : type_of% @modesNear_sinModeDeriv := by
  intro N lit hN hlit a M
  exact modesNear_sinModeDeriv_of_forall_le (F := 2 * M) (Nat.le_add_right _ 1)
    fun i k _ ↦ abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a i k

/-- **The transposed family of `sin ((2m+1)β)` at any angle**, on the rows `i < N₁`: the
transposed words of `betaCoefSin` at the bias `(2 N₁ + 4)` times the bias of the modes, weight
`2i + 4`. For every mesh parameter, literal and node whose stored modes are within `2⁻⁶²` of
the exact modes at `β` for the frequencies up to `F`, with `2N₁ + 1 ≤ F`: the row `N₁ - 1`
reads the row `N₁`, of the frequency `2N₁ + 1`. -/
theorem modesNear_profTransposed_sinMode_of_forall_le {N₁ : ℕ} (hF : 2 * N₁ + 1 ≤ F)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ 1 / 2 ^ 62) :
    ModesNear N₁ (profTransposed sinMode) β
      (polTransposed (betaCoefSin N N₁ lit a) (betaBias N₁) N₁) ((2 * N₁ + 4) * betaBias N₁)
      stageWPolar where
  near := fun i hi ↦ by
    have h : 2 * i + 3 ≤ F := by omega
    rw [cast_stageWPolar]
    exact abs_profTransposed_sinMode_sub_le_of_forall_le hmodes h hi.le
  size := fun i _ ↦ by
    rw [cast_stageWPolar]
    exact abs_profTransposed_sinMode_le i β

/-- `InverseResidual.modesNear_profTransposed_sinMode` is the case of a node of a mesh with
sound words. -/
example : type_of% @modesNear_profTransposed_sinMode := by
  intro N lit hN hlit a N₁
  exact modesNear_profTransposed_sinMode_of_forall_le (F := 2 * N₁ + 1) le_rfl
    fun i k _ ↦ abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a i k

/-- **The transposed family of `(2m+1) cos ((2m+1)β)` at any angle**, on the rows `i < N₁`:
the transposed words of `betaCoefDCos` at the bias `(2 N₁ + 4)` times the bias of the modes,
weight `3 (2i+1) + (i+1) (2(i+1)+1) + i (2(i-1)+1)`. For every mesh parameter, literal and
node whose stored modes are within `2⁻⁶²` of the exact modes at `β` for the frequencies up to
`F`, with `2N₁ + 1 ≤ F`. -/
theorem modesNear_profTransposed_sinModeDeriv_of_forall_le {N₁ : ℕ} (hF : 2 * N₁ + 1 ≤ F)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ 1 / 2 ^ 62) :
    ModesNear N₁ (profTransposed sinModeDeriv) β
      (polTransposed (betaCoefDCos N N₁ lit a) (betaBias N₁) N₁) ((2 * N₁ + 4) * betaBias N₁)
      stageWPolarDeriv where
  near := fun i hi ↦ by
    have h : 2 * i + 3 ≤ F := by omega
    rw [cast_stageWPolarDeriv]
    exact abs_profTransposed_sinModeDeriv_sub_le_of_forall_le hmodes h hi
  size := fun i _ ↦ by
    rw [cast_stageWPolarDeriv]
    exact abs_profTransposed_sinModeDeriv_le i β

/-- `InverseResidual.modesNear_profTransposed_sinModeDeriv` is the case of a node of a mesh
with sound words. -/
example : type_of% @modesNear_profTransposed_sinModeDeriv := by
  intro N lit hN hlit a N₁
  exact modesNear_profTransposed_sinModeDeriv_of_forall_le (F := 2 * N₁ + 1) le_rfl
    fun i k _ ↦ abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a i k

/-! ### The record of the profile -/

/-- **The four families of modes of a profile are near their words at every angle whose words
are near up to the frequency `2N₁ + 1`.** For every mesh parameter `N`, literal `lit`, node
index `a`, angle `β`, number of rows `N₁` and frequency bound `F ≥ 2N₁ + 1`: if the stored
modes of the node are within `2⁻⁶²` of the exact modes at `β` for the frequencies up to `F`,
then `OddPrograms.ProfileModesAt N₁ N lit a β` holds, the record that the six first stages of
the profile ask of a node. The angle need not be a node of a mesh. -/
theorem profileModesAt_of_forall_le {N₁ : ℕ} (hF : 2 * N₁ + 1 ≤ F)
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ F, |betaModesOf N lit a i k - trigModes β i k| ≤ 1 / 2 ^ 62) :
    ProfileModesAt N₁ N lit a β := by
  have h : 2 * N₁ ≤ F + 1 := by omega
  exact ⟨modesNear_sinMode_of_forall_le h hmodes, modesNear_sinModeDeriv_of_forall_le h hmodes,
    modesNear_profTransposed_sinMode_of_forall_le hF hmodes,
    modesNear_profTransposed_sinModeDeriv_of_forall_le hF hmodes⟩

/-- `OddPrograms.profileModesAt_betaNode` is the case of a node of a mesh with sound words. -/
example : type_of% @profileModesAt_betaNode := by
  intro N lit hN hlit a N₁
  exact profileModesAt_of_forall_le (F := 2 * N₁ + 1) le_rfl
    fun i k _ ↦ abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a i k

end NavierStokes.Nonuniqueness.Exact.OddBall
