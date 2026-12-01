/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageSound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The transposed coefficients of the polar stage of the profile at a mesh node

## Motivation

The polar first stage of the profile in the row program of the operator family of (4.77) of
arXiv:2509.25116v3 (p. 43) combines the radial rows with the natural numbers
`polTransposed c b N₁ i = 3 c_i + (i+1) c_{i+1} + 2 b N₁ - i c_{i-1}`, where `c` is the biased
coefficient function of `sin ((2m+1)β)` or of its derivative at a mesh node. How far is the
transposed mode `3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}` at the node from this number without its
bias `(2 N₁ + 4) b`, on the grid `2^-62`?

## The idea

The subtraction of natural numbers in `polTransposed` does not truncate as soon as
`c_{i-1} ≤ 2b` and `i ≤ N₁`, and then the number less its bias is
`3 (c_i - b) + (i+1) (c_{i+1} - b) - i (c_{i-1} - b)` (`cast_transposed_coef_sub`). The two
coefficient functions of the profile are a bias plus a word below `2^64` times at most `2M+1`,
less the same multiple of `2^63`, so they are at most twice the bias. The errors of the three
modes add up with the weights `3`, `i + 1`, `i` (`abs_profTransposed_sub_le`).

## Main results

* `betaCoefSin_le` (all meshes, all literals, all nodes, all `m`), `betaCoefDCos_le` (all
  `m ≤ M`): the two coefficient functions are at most twice their bias.
* `abs_profTransposed_sub_polTransposed_le` (all families, all coefficient functions with
  `c (i-1) ≤ 2b`, all `i ≤ N₁`): the transposed mode against the transposed coefficient.
* `abs_profTransposed_sinMode_node_sub_le` (all meshes with sound words, all nodes, all
  `i ≤ N₁`), `abs_profTransposed_sinModeDeriv_node_sub_le` (all `i < N₁`): the two instances
  at a mesh node, with the weights `2i + 4` and
  `3 (2i+1) + (i+1) (2(i+1)+1) + i (2(i-1)+1)`.

## Relations

`polTransposed` (`Exact/InverseResidual/OperatorRowPrograms.lean`); `profTransposed`,
`abs_profTransposed_sub_le`, `cast_transposed_coef_sub`
(`Exact/InverseResidual/PolarTransposed.lean`); `abs_sinMode_node_sub_le`,
`abs_sinModeDeriv_node_sub_le` (`Exact/InverseResidual/NodeModes.lean`);
`SpectralProfile.betaCoefSin`, `betaCoefDCos`, `betaBias`, `betaWord_lt`
(`Profile/ResidualBetaCoefficients.lean`). The two instances are the hypothesis on the
transposed modes of `OperatorKernel.DataNear.abs_ppolEntry_sub_le`
(`Exact/InverseResidual/OperatorDataNear.lean`), for the entries `18` and `21` of the first
stages.

## What stays open

The entries of the first stages at a node are not stated here: each is one application of a
result of `OperatorDataNear.lean` to a node result of `NodeModes.lean` or of this module, and
they are written out in `OperatorStageEntries.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue betaWord
  betaWord_lt betaBias betaCoefSin betaCoefDCos)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode sinMode sinModeDeriv profRow)

/-! ### The sizes of the two coefficient functions of the profile -/

/-- The biased coefficient of `sin ((2m+1)β)` is at most twice the bias, for every mesh, node
and `m`. -/
theorem betaCoefSin_le (N M lit a m : ℕ) : betaCoefSin N M lit a m ≤ 2 * betaBias M := by
  have hw := betaWord_lt (N := N) (lit := lit) 1 (2 * m + 1) a
  have hb : 2 ^ 63 ≤ betaBias M := by
    unfold betaBias
    exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold betaCoefSin
  omega

/-- The biased coefficient of `(2m+1) cos ((2m+1)β)` is at most twice the bias, for `m ≤ M`. -/
theorem betaCoefDCos_le (N lit a : ℕ) {M m : ℕ} (hm : m ≤ M) :
    betaCoefDCos N M lit a m ≤ 2 * betaBias M := by
  have hw := betaWord_lt (N := N) (lit := lit) 0 (2 * m + 1) a
  have hP : (2 * m + 1) * betaWord N lit 0 (2 * m + 1) a ≤ (2 * m + 1) * 2 ^ 64 :=
    Nat.mul_le_mul_left _ hw.le
  have hb : (2 * M + 1) * 2 ^ 63 ≤ betaBias M := by
    unfold betaBias
    calc (2 * M + 1) * 2 ^ 63 = 2 ^ 63 * (2 * M + 1) := Nat.mul_comm _ _
      _ ≤ 2 ^ 63 * (2 * M + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  unfold betaCoefDCos
  omega

/-! ### The transposed coefficient against the transposed mode -/

/-- **The transposed coefficient of a mode family.** If `κ_m(β)` is within `ω_m 2⁻⁶²` of
`(c_m - b) / 2^62` at the three indices `i`, `i + 1`, `i - 1`, with `c_{i-1} ≤ 2b` and
`i ≤ N₁`, then the transposed mode `3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}` at `β` is within
`(3 ω_i + (i+1) ω_{i+1} + i ω_{i-1}) 2⁻⁶²` of `polTransposed c b N₁ i` less its bias
`(2 N₁ + 4) b`, over `2^62`. -/
theorem abs_profTransposed_sub_polTransposed_le {κ : ℕ → ℝ → ℝ} {β : ℝ} {c : ℕ → ℕ}
    {b N₁ i : ℕ} {ω : ℕ → ℝ}
    (h0 : |κ i β - ((c i : ℝ) - b) / 2 ^ 62| ≤ ω i / 2 ^ 62)
    (h1 : |κ (i + 1) β - ((c (i + 1) : ℝ) - b) / 2 ^ 62| ≤ ω (i + 1) / 2 ^ 62)
    (h2 : |κ (i - 1) β - ((c (i - 1) : ℝ) - b) / 2 ^ 62| ≤ ω (i - 1) / 2 ^ 62)
    (hc : c (i - 1) ≤ 2 * b) (hi : i ≤ N₁) :
    |profTransposed κ i β -
        ((polTransposed c b N₁ i : ℝ) - ((2 * N₁ + 4) * b : ℕ)) / 2 ^ 62| ≤
      (3 * ω i + ((i : ℝ) + 1) * ω (i + 1) + (i : ℝ) * ω (i - 1)) / 2 ^ 62 := by
  have h : |profTransposed κ i β -
      (3 * ((c i : ℝ) - b) + ((i : ℝ) + 1) * ((c (i + 1) : ℝ) - b) -
        (i : ℝ) * ((c (i - 1) : ℝ) - b)) / 2 ^ 62| ≤
      (3 * ω i + ((i : ℝ) + 1) * ω (i + 1) + (i : ℝ) * ω (i - 1)) / 2 ^ 62 :=
    abs_profTransposed_sub_le (c := fun m ↦ (c m : ℝ) - b) (w := ω) h0 h1 h2
  have e : ((polTransposed c b N₁ i : ℝ) - ((2 * N₁ + 4) * b : ℕ)) =
      3 * ((c i : ℝ) - b) + ((i : ℝ) + 1) * ((c (i + 1) : ℝ) - b) -
        (i : ℝ) * ((c (i - 1) : ℝ) - b) :=
    cast_transposed_coef_sub hc hi
  rw [e]
  exact h

/-- **The transposed coefficient of `sin ((2m+1)β)` at a mesh node.** For a mesh with sound
words, a node `a` and `i ≤ N₁`: the transposed mode of `sinMode` at the node is within
`(2i + 4) 2⁻⁶²` of the transposed coefficient of `betaCoefSin` less its bias, over `2^62`. -/
theorem abs_profTransposed_sinMode_node_sub_le {N lit : ℕ} (hN : 0 < N)
    (hlit : WordsSound N lit) (a : ℕ) {N₁ i : ℕ} (hi : i ≤ N₁) :
    |profTransposed sinMode i (betaNode N a) -
        ((polTransposed (betaCoefSin N N₁ lit a) (betaBias N₁) N₁ i : ℝ) -
          ((2 * N₁ + 4) * betaBias N₁ : ℕ)) / 2 ^ 62| ≤ (2 * (i : ℝ) + 4) / 2 ^ 62 := by
  have h : |profTransposed sinMode i (betaNode N a) -
      ((polTransposed (betaCoefSin N N₁ lit a) (betaBias N₁) N₁ i : ℝ) -
        ((2 * N₁ + 4) * betaBias N₁ : ℕ)) / 2 ^ 62| ≤
      (3 * (1 : ℝ) + ((i : ℝ) + 1) * 1 + (i : ℝ) * 1) / 2 ^ 62 :=
    abs_profTransposed_sub_polTransposed_le (κ := sinMode) (β := betaNode N a)
      (c := betaCoefSin N N₁ lit a) (b := betaBias N₁) (ω := fun _ ↦ 1)
      (abs_sinMode_node_sub_le hN hlit a N₁ i) (abs_sinMode_node_sub_le hN hlit a N₁ (i + 1))
      (abs_sinMode_node_sub_le hN hlit a N₁ (i - 1)) (betaCoefSin_le N N₁ lit a (i - 1)) hi
  have e : (3 * (1 : ℝ) + ((i : ℝ) + 1) * 1 + (i : ℝ) * 1) = 2 * (i : ℝ) + 4 := by ring
  rw [← e]
  exact h

/-- **The transposed coefficient of `(2m+1) cos ((2m+1)β)` at a mesh node.** For a mesh with
sound words, a node `a` and `i < N₁`: the transposed mode of `sinModeDeriv` at the node is
within `(3 (2i+1) + (i+1) (2(i+1)+1) + i (2(i-1)+1)) 2⁻⁶²` of the transposed coefficient of
`betaCoefDCos` less its bias, over `2^62` (`i - 1` is `0` for `i = 0`). -/
theorem abs_profTransposed_sinModeDeriv_node_sub_le {N lit : ℕ} (hN : 0 < N)
    (hlit : WordsSound N lit) (a : ℕ) {N₁ i : ℕ} (hi : i < N₁) :
    |profTransposed sinModeDeriv i (betaNode N a) -
        ((polTransposed (betaCoefDCos N N₁ lit a) (betaBias N₁) N₁ i : ℝ) -
          ((2 * N₁ + 4) * betaBias N₁ : ℕ)) / 2 ^ 62| ≤
      (3 * (2 * (i : ℝ) + 1) + ((i : ℝ) + 1) * (2 * ((i + 1 : ℕ) : ℝ) + 1) +
        (i : ℝ) * (2 * ((i - 1 : ℕ) : ℝ) + 1)) / 2 ^ 62 :=
  abs_profTransposed_sub_polTransposed_le (κ := sinModeDeriv) (β := betaNode N a)
    (c := betaCoefDCos N N₁ lit a) (b := betaBias N₁) (ω := fun m ↦ 2 * (m : ℝ) + 1)
    (abs_sinModeDeriv_node_sub_le hN hlit a (show i ≤ N₁ by omega))
    (abs_sinModeDeriv_node_sub_le hN hlit a (show i + 1 ≤ N₁ by omega))
    (abs_sinModeDeriv_node_sub_le hN hlit a (show i - 1 ≤ N₁ by omega))
    (betaCoefDCos_le N lit a (show i - 1 ≤ N₁ by omega)) hi.le

end NavierStokes.Nonuniqueness.Exact.InverseResidual
