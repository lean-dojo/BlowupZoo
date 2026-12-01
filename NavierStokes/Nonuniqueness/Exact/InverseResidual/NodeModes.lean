/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.EvenResidual.PressureLaurent
public import NavierStokes.Nonuniqueness.Determinant.ResidualSplitNodes
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstScalars
public import NavierStokes.Nonuniqueness.Exact.Transport.FirstBridge
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionCertificate
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeFormBoundsSine
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The mode values at a mesh node from the stored words

## Motivation

The rows of the operator part of the residuals of (4.77) of arXiv:2509.25116v3 (p. 43) at a
node `β_a = a π / (2N)` are built from the values at `β_a` of eleven families of functions of
`β`: `sin ((2m+2)β)` with two derivatives and its quotient by `sin β` (the even field),
`sin ((2m+1)β)` with its derivative (the profile), `cos ((2m+1)β)` with its derivative, its
quotient by `cos β` and the derivative of that quotient (the pressure), and `cos (2mβ)` (the
table). A kernel program does not know these values. It reads the words of a checked table of
the mesh. How far is each value from the number that the program forms?

## The idea

A word of the table is `2^63 + 2^62 c` with `c` within `2^-62` of a cosine or a sine at the
node, so the stored modes `betaModesOf N lit a` are within `2^-62` of the exact modes
`trigModes β_a`. Each of the eleven functions is a fixed form of the exact modes: one mode, a
multiple of one mode, or a sum of modes with the weights `±2` (the two quotients). The program
forms the same form of the stored modes as a biased natural number (`betaCoefSinE` and its
companions, with the decodings `betaCoefSinE_sub` and so on). A form with the weights `c_i`
changes by at most `(∑ |c_i|) r` when the modes change by `r`. So each value is within
`w_m 2^-62` of the program's number, with `w_m` the sum of the weights: `1`, `2m+2`, `(2m+2)²`
and `2m+2` for the even sine, its derivatives and its quotient; `1` and `2m+1` for the odd
sine; `1`, `2m+1`, `2m+1` and `2m(m+1)` for the odd cosine, its derivative, its quotient and
the derivative of the quotient; `1` for the table.

## Main results

The bounds hold for every mesh `N`, every literal, every node `a` and every `β` at which the
stored modes are within `ε` of the exact ones (scope: all); the derivatives ask for `m ≤ M`,
the two quotients for `M < 2^14` and `m ≤ M`. The forms `..._node_...` are the case of a mesh
with sound words (`WordsSound N lit`) at `β = betaNode N a`, with `ε = 2^-62`.

* `evenMode_eq_trigModes`, `evenModeDeriv_eq_derivModes`, `evenModeDeriv2_eq_derivModes`,
  `evenModeQuot_eq_divSinModes`, `sinMode_eq_trigModes`, `sinModeDeriv_eq_derivModes`,
  `pressMode_eq_trigModes`, `pressModeDeriv_eq_derivModes`, `cosQuotMode_eq_divCosModes`,
  `cosQuotModeDeriv_eq_divCosModes`, `cos_two_mul_eq_trigModes` (all `m`, all `β`): the
  eleven functions as forms of the exact modes.
* `abs_evenMode_sub_le`, `abs_evenModeDeriv_sub_le`, `abs_evenModeDeriv2_sub_le`,
  `abs_evenModeQuot_sub_le`, `abs_sinMode_sub_le`, `abs_sinModeDeriv_sub_le`,
  `abs_pressMode_sub_le`, `abs_pressModeDeriv_sub_le`, `abs_cosQuotMode_sub_le`,
  `abs_cos_two_mul_sub_le`: ten functions against the coefficients `betaCoefSinE`,
  `betaCoefDCosE`, `betaCoefDDSinE`, `betaCoefQE`, `betaCoefSin`, `betaCoefDCos`,
  `betaCoefCosO`, `betaCoefDSinNegO`, `betaCoefDCO`, `betaCoefCosT`, and the same names with
  `_node_` at a node of a mesh with sound words.
* `abs_cosQuotModeDeriv_sub_le`: the derivative of the quotient against its form at the
  stored modes. No coefficient function is defined for it.
* `betaCoefCosT`, `betaCoefCosT_sub`, `natAbs_betaCoefCosT_sub_le`: the coefficient of the
  table mode `cos (2mβ)`, its decoding and its size.
* `abs_sin_betaNode_sub_le`, `abs_cos_betaNode_sub_le`: the two node constants from the words
  `sinWord`, `cosWord`.
* `abs_evenMode_node_sub_betaSinCoef_le`, `abs_evenModeDeriv_node_sub_betaDSinCoef_le`: the
  even sine and its derivative against level 8's coefficients with the small biases.

## Relations

The functions are `EvenResidual.evenMode`, `evenModeDeriv`, `evenModeDeriv2`, `evenModeQuot`
(`EvenResidual/FieldRows.lean`), `Determinant.sinMode`, `sinModeDeriv`
(`Determinant/ProfileLaurent.lean`), `EvenResidual.pressMode`, `pressModeDeriv`,
`cosQuotMode`, `cosQuotModeDeriv` (`EvenResidual/PressureLaurent.lean`). The coefficients and
their decodings are `EigenResidual.betaCoefSinE` to `betaCoefDCO` with `betaBiasE`
(`ExactCert/EigenResidual/BetaCoefficients.lean`) and `SpectralProfile.betaCoefSin`,
`betaCoefDCos` with `betaBias` (`Profile/ResidualBetaCoefficients.lean`); none is redefined.
The stored modes against the exact ones are `November.abs_betaModesOf_sub_trigModes_le`
(`Exact/Transport/FirstBridge.lean`) from `FiniteRank.WordsSound`
(`Profile/FiniteRank/FactorNodes.lean`). The changes of the forms with the modes are
`TrigPoly2.abs_derivModes_zero_sub_le`, `abs_divCosModes_odd_sub_le` (`ModeFormBounds.lean`)
and `TrigPoly2.abs_derivModes_one_sub_le`, `abs_derivModes_derivModes_one_sub_le`,
`abs_divSinModes_even_sub_le`, `abs_divCosModes_derivModes_odd_sub_le`
(`ModeFormBoundsSine.lean`). `EigenResidual.cosMode_eq_trigModes` and
`cosModeDeriv_eq_derivModes` (`ExactCert/EigenResidual/FirstScalars.lean`) give the forms of
the pressure modes, which are `FiniteRank.cosMode` and `cosModeDeriv` under other names. The
node constants are `FiniteRank.abs_sin_sub_sinWord`, `abs_cos_sub_cosWord`
(`Profile/FiniteRank/InteractionCertificate.lean`), and the coefficients with the small biases
are `FiniteRank.betaSinCoef`, `betaDSinCoef` (`Profile/FiniteRank/InteractionFactors.lean`).
`InverseResidual.FirstStages` takes the bounds as the hypothesis on the modes of a first
stage.

## What stays open

No coefficient function is written for `cosQuotModeDeriv`: the rows `evPressRow0` and
`evPressRow1` do not use it. The mesh `1212` of this lane is too small for the operator
family, which needs `N ≥ 1304`; the words of a larger mesh are not checked here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile (betaWord betaModesOf betaBias betaCoefSin betaCoefDCos
  betaCoefSin_sub betaCoefDCos_sub abs_betaModesOf_le natAbs_le_of_abs_le)
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound sinWord cosWord abs_sin_sub_sinWord
  abs_cos_sub_cosWord cosQuotientCoeff dsinPart betaSinCoef betaDSinCoef betaSinCoef_sub
  betaDSinCoef_sub abs_sinPart_sub_le abs_dsinPart_sub_le)
open NavierStokes.Nonuniqueness.Determinant (betaNode sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv evenModeDeriv2 evenModeQuot
  pressMode pressModeDeriv cosQuotMode cosQuotModeDeriv)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefSinE betaCoefDCosE
  betaCoefDDSinE betaCoefQE betaCoefCosO betaCoefDSinNegO betaCoefDCO betaCoefSinE_sub
  betaCoefDCosE_sub betaCoefDDSinE_sub betaCoefQE_sub betaCoefCosO_sub betaCoefDSinNegO_sub
  betaCoefDCO_sub cosMode_eq_trigModes cosModeDeriv_eq_derivModes)
open NavierStokes.Nonuniqueness.Exact.November (abs_betaModesOf_sub_trigModes_le)

/-! ### Decoding and the stored modes -/

/-- A biased natural number that decodes to `2^62 v` gives `v` after the bias is removed and
the result is divided by `2^62`. -/
theorem decode_div {c b : ℕ} {v : ℝ} (h : (c : ℝ) - b = 2 ^ 62 * v) :
    ((c : ℝ) - b) / 2 ^ 62 = v := by
  rw [h, mul_div_cancel_left₀ _ (by positivity)]

/-- The hypothesis on the stored modes of a node with its two sides exchanged: the exact modes
are within `ε` of the stored ones. -/
theorem abs_trigModes_sub_betaModesOf_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (i : Fin 2) (k : ℕ) : |trigModes β i k - betaModesOf N lit a i k| ≤ ε := by
  rw [abs_sub_comm]
  exact hmodes i k

/-- The stored modes of the node `a` of a mesh with sound words are within `2⁻⁶²` of the exact
modes at `betaNode N a`, for every frequency. -/
theorem abs_betaModesOf_sub_trigModes_betaNode_le {N lit : ℕ} (hN : 0 < N)
    (hlit : WordsSound N lit) (a : ℕ) (i : Fin 2) (k : ℕ) :
    |betaModesOf N lit a i k - trigModes (betaNode N a) i k| ≤ 1 / 2 ^ 62 :=
  abs_betaModesOf_sub_trigModes_le hN hlit a i k

/-! ### The functions of `β` as forms of the exact modes -/

/-- `sin ((2m+2)β)` is the exact sine mode of the frequency `2m+2`, for every `m` and `β`. -/
theorem evenMode_eq_trigModes (m : ℕ) (β : ℝ) : evenMode m β = trigModes β 1 (2 * m + 2) := by
  have hk : ((2 * m + 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by push_cast; ring
  change Real.sin ((2 * (m : ℝ) + 2) * β) = Real.sin (((2 * m + 2 : ℕ) : ℝ) * β)
  rw [hk]

/-- `(2m+2) cos ((2m+2)β)` is the derivative form of the exact modes at the sine of the
frequency `2m+2`, for every `m` and `β`. -/
theorem evenModeDeriv_eq_derivModes (m : ℕ) (β : ℝ) :
    evenModeDeriv m β = derivModes (trigModes β) 1 (2 * m + 2) := by
  have hk : ((2 * m + 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by push_cast; ring
  change (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β) =
    ((2 * m + 2 : ℕ) : ℝ) * Real.cos (((2 * m + 2 : ℕ) : ℝ) * β)
  rw [hk]

/-- `-(2m+2)² sin ((2m+2)β)` is the second derivative form of the exact modes at the sine of
the frequency `2m+2`, for every `m` and `β`. -/
theorem evenModeDeriv2_eq_derivModes (m : ℕ) (β : ℝ) :
    evenModeDeriv2 m β = derivModes (derivModes (trigModes β)) 1 (2 * m + 2) := by
  have hk : ((2 * m + 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by push_cast; ring
  change -(2 * (m : ℝ) + 2) ^ 2 * Real.sin ((2 * (m : ℝ) + 2) * β) =
    ((2 * m + 2 : ℕ) : ℝ) * (-((2 * m + 2 : ℕ) : ℝ) * Real.sin (((2 * m + 2 : ℕ) : ℝ) * β))
  rw [hk]
  ring

/-- The quotient `sin ((2m+2)β) / sin β`, which is `2 ∑_{i ≤ m} cos ((2i+1)β)`, is the
quotient form of the exact modes at the sine of the frequency `2m+2`, for every `m` and `β`. -/
theorem evenModeQuot_eq_divSinModes (m : ℕ) (β : ℝ) :
    evenModeQuot m β = divSinModes (trigModes β) 1 (2 * m + 2) := by
  rw [evenModeQuot, show 2 * m + 2 = 2 * (m + 1) by ring, divSinModes_one_even]
  refine sum_congr rfl fun i _ ↦ ?_
  have hk : ((2 * i + 1 : ℕ) : ℝ) = 2 * (i : ℝ) + 1 := by push_cast; ring
  change 2 * Real.cos ((2 * (i : ℝ) + 1) * β) = 2 * Real.cos (((2 * i + 1 : ℕ) : ℝ) * β)
  rw [hk]

/-- `sin ((2m+1)β)` is the exact sine mode of the frequency `2m+1`, for every `m` and `β`. -/
theorem sinMode_eq_trigModes (m : ℕ) (β : ℝ) : sinMode m β = trigModes β 1 (2 * m + 1) := by
  have hk : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  change Real.sin ((2 * (m : ℝ) + 1) * β) = Real.sin (((2 * m + 1 : ℕ) : ℝ) * β)
  rw [hk]

/-- `(2m+1) cos ((2m+1)β)` is the derivative form of the exact modes at the sine of the
frequency `2m+1`, for every `m` and `β`. -/
theorem sinModeDeriv_eq_derivModes (m : ℕ) (β : ℝ) :
    sinModeDeriv m β = derivModes (trigModes β) 1 (2 * m + 1) := by
  have hk : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  change (2 * (m : ℝ) + 1) * Real.cos ((2 * (m : ℝ) + 1) * β) =
    ((2 * m + 1 : ℕ) : ℝ) * Real.cos (((2 * m + 1 : ℕ) : ℝ) * β)
  rw [hk]

/-- The pressure mode `cos ((2m+1)β)` is the exact cosine mode of the frequency `2m+1`: it is
`FiniteRank.cosMode` under another name. -/
theorem pressMode_eq_trigModes (m : ℕ) (β : ℝ) : pressMode m β = trigModes β 0 (2 * m + 1) :=
  cosMode_eq_trigModes m β

/-- The derivative `-(2m+1) sin ((2m+1)β)` of the pressure mode is the derivative form of the
exact modes at the cosine of the frequency `2m+1`: it is `FiniteRank.cosModeDeriv` under
another name. -/
theorem pressModeDeriv_eq_derivModes (m : ℕ) (β : ℝ) :
    pressModeDeriv m β = derivModes (trigModes β) 0 (2 * m + 1) :=
  cosModeDeriv_eq_derivModes m β

/-- The coefficient of the constant in `cos ((2m+1)β) / cos β` is `(-1)^m`. -/
theorem cosQuotientCoeff_zero (m : ℕ) : cosQuotientCoeff m 0 = (-1) ^ m := by
  unfold cosQuotientCoeff
  rw [ite_eq_right (Nat.not_lt_zero m), ite_eq_left (rfl : (0 : ℕ) = 0)]

/-- The coefficient of `cos ((2s+2)β)` in `cos ((2m+1)β) / cos β` is `2 (-1)^(m-1-s)`, for
`s < m`. -/
theorem cosQuotientCoeff_succ_of_lt {m s : ℕ} (hs : s < m) :
    cosQuotientCoeff m (s + 1) = 2 * (-1) ^ (m - 1 - s) := by
  unfold cosQuotientCoeff
  rw [ite_eq_right (show ¬ m < s + 1 by omega), ite_eq_right (show ¬ s + 1 = 0 by omega),
    show m - (s + 1) = m - 1 - s by omega]

/-- **The quotient of a pressure mode by `cos β` is the stored form at the exact modes.** For
every `m` and `β`, `cosQuotMode m β`, the cosine sum that extends `cos ((2m+1)β) / cos β`, is
`divCosModes` of the exact modes at the cosine of the frequency `2m+1`. -/
theorem cosQuotMode_eq_divCosModes (m : ℕ) (β : ℝ) :
    cosQuotMode m β = divCosModes (trigModes β) 0 (2 * m + 1) := by
  have h0 : (cosQuotientCoeff m 0 : ℝ) * Real.cos (2 * ((0 : ℕ) : ℝ) * β) =
      (-1) ^ m * trigModes β 0 0 := by
    have e : 2 * ((0 : ℕ) : ℝ) * β = ((0 : ℕ) : ℝ) * β := by
      rw [Nat.cast_zero]
      ring
    change (cosQuotientCoeff m 0 : ℝ) * Real.cos (2 * ((0 : ℕ) : ℝ) * β) =
      (-1) ^ m * Real.cos (((0 : ℕ) : ℝ) * β)
    rw [e, cosQuotientCoeff_zero]
    push_cast
    ring
  have hs : ∀ s ∈ range m, (cosQuotientCoeff m (s + 1) : ℝ) *
      Real.cos (2 * ((s + 1 : ℕ) : ℝ) * β) =
        2 * (-1) ^ (m - 1 - s) * trigModes β 0 (2 * s + 2) := fun s hs ↦ by
    have hk : ((2 * s + 2 : ℕ) : ℝ) = 2 * ((s + 1 : ℕ) : ℝ) := by push_cast; ring
    change (cosQuotientCoeff m (s + 1) : ℝ) * Real.cos (2 * ((s + 1 : ℕ) : ℝ) * β) =
      2 * (-1) ^ (m - 1 - s) * Real.cos (((2 * s + 2 : ℕ) : ℝ) * β)
    rw [cosQuotientCoeff_succ_of_lt (mem_range.mp hs), hk]
    push_cast
    ring
  rw [divCosModes_odd, cosQuotMode, sum_range_succ', h0, sum_congr rfl hs]
  ring

/-- **The derivative of the quotient of a pressure mode by `cos β` as a form of the exact
modes.** For every `m` and `β`, `cosQuotModeDeriv m β` is `divCosModes` of the derivative form
of the exact modes at the cosine of the frequency `2m+1`. -/
theorem cosQuotModeDeriv_eq_divCosModes (m : ℕ) (β : ℝ) :
    cosQuotModeDeriv m β = divCosModes (derivModes (trigModes β)) 0 (2 * m + 1) := by
  have h0 : (cosQuotientCoeff m 0 : ℝ) *
      (-(2 * ((0 : ℕ) : ℝ)) * Real.sin (2 * ((0 : ℕ) : ℝ) * β)) =
        (-1) ^ m * derivModes (trigModes β) 0 0 := by
    rw [derivModes_zero, Nat.cast_zero]
    ring
  have hs : ∀ s ∈ range m, (cosQuotientCoeff m (s + 1) : ℝ) *
      (-(2 * ((s + 1 : ℕ) : ℝ)) * Real.sin (2 * ((s + 1 : ℕ) : ℝ) * β)) =
        2 * (-1) ^ (m - 1 - s) * derivModes (trigModes β) 0 (2 * s + 2) := fun s hs ↦ by
    have hk : ((2 * s + 2 : ℕ) : ℝ) = 2 * ((s + 1 : ℕ) : ℝ) := by push_cast; ring
    change (cosQuotientCoeff m (s + 1) : ℝ) *
        (-(2 * ((s + 1 : ℕ) : ℝ)) * Real.sin (2 * ((s + 1 : ℕ) : ℝ) * β)) =
      2 * (-1) ^ (m - 1 - s) *
        (-((2 * s + 2 : ℕ) : ℝ) * Real.sin (((2 * s + 2 : ℕ) : ℝ) * β))
    rw [cosQuotientCoeff_succ_of_lt (mem_range.mp hs), hk]
    push_cast
    ring
  rw [divCosModes_odd, cosQuotModeDeriv, sum_range_succ', h0, sum_congr rfl hs]
  ring

/-- The table mode `cos (2mβ)` is the exact cosine mode of the frequency `2m`, for every `m`
and `β`. -/
theorem cos_two_mul_eq_trigModes (m : ℕ) (β : ℝ) :
    Real.cos (2 * (m : ℝ) * β) = trigModes β 0 (2 * m) := by
  have hk : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  change Real.cos (2 * (m : ℝ) * β) = Real.cos (((2 * m : ℕ) : ℝ) * β)
  rw [hk]

/-! ### The even field: `sin ((2m+2)β)`, its derivatives and its quotient -/

/-- **The even sine mode from one word.** If the stored modes of the node `a` are within `ε`
of the exact modes at `β`, then `sin ((2m+2)β)` is within `ε` of `betaCoefSinE` without its
bias over `2^62`, for every `M` and `m`. -/
theorem abs_evenMode_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (M m : ℕ) :
    |evenMode m β - ((betaCoefSinE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤ ε := by
  rw [decode_div (betaCoefSinE_sub m a), evenMode_eq_trigModes, abs_sub_comm]
  exact hmodes 1 (2 * m + 2)

/-- **The derivative of the even sine mode from one word.** If the stored modes of the node
`a` are within `ε` of the exact modes at `β`, then `(2m+2) cos ((2m+2)β)` is within
`(2m+2) ε` of `betaCoefDCosE` without its bias over `2^62`, for `m ≤ M`. -/
theorem abs_evenModeDeriv_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {M m : ℕ} (hm : m ≤ M) :
    |evenModeDeriv m β - ((betaCoefDCosE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) * ε := by
  rw [decode_div (betaCoefDCosE_sub hm a), evenModeDeriv_eq_derivModes]
  exact (abs_derivModes_one_sub_le (abs_trigModes_sub_betaModesOf_le hmodes)
    (2 * m + 2)).trans_eq (by push_cast; ring)

/-- **The second derivative of the even sine mode from one word.** If the stored modes of the
node `a` are within `ε` of the exact modes at `β`, then `-(2m+2)² sin ((2m+2)β)` is within
`(2m+2)² ε` of `betaCoefDDSinE` without its bias over `2^62`, for `m ≤ M`. -/
theorem abs_evenModeDeriv2_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {M m : ℕ} (hm : m ≤ M) :
    |evenModeDeriv2 m β - ((betaCoefDDSinE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) ^ 2 * ε := by
  rw [decode_div (betaCoefDDSinE_sub hm a), evenModeDeriv2_eq_derivModes]
  exact (abs_derivModes_derivModes_one_sub_le (abs_trigModes_sub_betaModesOf_le hmodes)
    (2 * m + 2)).trans_eq (by push_cast; ring)

/-- **The quotient of the even sine mode by `sin β` from prefix sums of words.** If the stored
modes of the node `a` are within `ε` of the exact modes at `β`, then
`2 ∑_{i ≤ m} cos ((2i+1)β)` is within `(2m+2) ε` of `betaCoefQE` without its bias over `2^62`,
for `M < 2^14` and `m ≤ M`. -/
theorem abs_evenModeQuot_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {M : ℕ} (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) :
    |evenModeQuot m β - ((betaCoefQE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) * ε := by
  rw [decode_div (betaCoefQE_sub hM hm a), evenModeQuot_eq_divSinModes]
  have h := abs_divSinModes_even_sub_le (abs_trigModes_sub_betaModesOf_le hmodes) (m + 1)
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at h
  exact h.trans_eq (by push_cast; ring)

/-! ### The profile: `sin ((2m+1)β)` and its derivative -/

/-- **The odd sine mode from one word.** If the stored modes of the node `a` are within `ε` of
the exact modes at `β`, then `sin ((2m+1)β)` is within `ε` of `betaCoefSin` without its bias
over `2^62`, for every `M` and `m`. -/
theorem abs_sinMode_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (M m : ℕ) :
    |sinMode m β - ((betaCoefSin N M lit a m : ℝ) - betaBias M) / 2 ^ 62| ≤ ε := by
  rw [decode_div (betaCoefSin_sub m a), sinMode_eq_trigModes, abs_sub_comm]
  exact hmodes 1 (2 * m + 1)

/-- **The derivative of the odd sine mode from one word.** If the stored modes of the node `a`
are within `ε` of the exact modes at `β`, then `(2m+1) cos ((2m+1)β)` is within `(2m+1) ε` of
`betaCoefDCos` without its bias over `2^62`, for `m ≤ M`. -/
theorem abs_sinModeDeriv_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {M m : ℕ} (hm : m ≤ M) :
    |sinModeDeriv m β - ((betaCoefDCos N M lit a m : ℝ) - betaBias M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) * ε := by
  rw [decode_div (betaCoefDCos_sub hm a), sinModeDeriv_eq_derivModes]
  exact (abs_derivModes_one_sub_le (abs_trigModes_sub_betaModesOf_le hmodes)
    (2 * m + 1)).trans_eq (by push_cast; ring)

/-! ### The pressure: `cos ((2m+1)β)`, its derivative and its quotient by `cos β` -/

/-- **The pressure mode from one word.** If the stored modes of the node `a` are within `ε` of
the exact modes at `β`, then `cos ((2m+1)β)` is within `ε` of `betaCoefCosO` without its bias
over `2^62`, for every `M` and `m`. -/
theorem abs_pressMode_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (M m : ℕ) :
    |pressMode m β - ((betaCoefCosO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤ ε := by
  rw [decode_div (betaCoefCosO_sub m a), pressMode_eq_trigModes, abs_sub_comm]
  exact hmodes 0 (2 * m + 1)

/-- **The derivative of the pressure mode from one word.** If the stored modes of the node `a`
are within `ε` of the exact modes at `β`, then `-(2m+1) sin ((2m+1)β)` is within `(2m+1) ε` of
`betaCoefDSinNegO` without its bias over `2^62`, for `m ≤ M`. -/
theorem abs_pressModeDeriv_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {M m : ℕ} (hm : m ≤ M) :
    |pressModeDeriv m β - ((betaCoefDSinNegO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) * ε := by
  rw [decode_div (betaCoefDSinNegO_sub hm a), pressModeDeriv_eq_derivModes]
  exact (abs_derivModes_zero_sub_le (abs_trigModes_sub_betaModesOf_le hmodes)
    (2 * m + 1)).trans_eq (by push_cast; ring)

/-- **The quotient of the pressure mode by `cos β` from prefix sums of words.** If the stored
modes of the node `a` are within `ε` of the exact modes at `β`, then `cosQuotMode m β`, which
extends `cos ((2m+1)β) / cos β`, is within `(2m+1) ε` of `betaCoefDCO` without its bias over
`2^62`, for `M < 2^14` and `m ≤ M`. -/
theorem abs_cosQuotMode_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {M : ℕ} (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) :
    |cosQuotMode m β - ((betaCoefDCO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) * ε := by
  rw [decode_div (betaCoefDCO_sub hM hm a), cosQuotMode_eq_divCosModes]
  exact (abs_divCosModes_odd_sub_le (abs_trigModes_sub_betaModesOf_le hmodes) m).trans_eq
    (by push_cast; ring)

/-- **The derivative of the quotient of the pressure mode by `cos β` against its stored
form.** If the stored modes of the node `a` are within `ε` of the exact modes at `β`, then
`cosQuotModeDeriv m β` is within `2m(m+1) ε` of the form `divCosModes (derivModes ·)` of the
stored modes at the cosine of the frequency `2m+1`. -/
theorem abs_cosQuotModeDeriv_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (m : ℕ) :
    |cosQuotModeDeriv m β - divCosModes (derivModes (betaModesOf N lit a)) 0 (2 * m + 1)| ≤
      2 * (m : ℝ) * ((m : ℝ) + 1) * ε := by
  rw [cosQuotModeDeriv_eq_divCosModes]
  exact (abs_divCosModes_derivModes_odd_sub_le (abs_trigModes_sub_betaModesOf_le hmodes)
    m).trans_eq (by push_cast; ring)

/-! ### The table: `cos (2mβ)` -/

/-- Biased `2^62 cos (2m β_a)`: the mode of a table of cosines of even frequencies, from the
word of the cosine of the frequency `2m` at the node `a`, with the bias `betaBiasE M`. -/
def betaCoefCosT (N M lit a m : ℕ) : ℕ := betaBiasE M - 2 ^ 63 + betaWord N lit 0 (2 * m) a

/-- Subtracting the bias decodes the coefficient of the table mode at the scale `2^62`, for
every `M`, `m` and node. -/
theorem betaCoefCosT_sub (N M lit a m : ℕ) :
    (betaCoefCosT N M lit a m : ℝ) - betaBiasE M = 2 ^ 62 * betaModesOf N lit a 0 (2 * m) := by
  have h1 : 2 ^ 63 ≤ betaBiasE M := by
    unfold betaBiasE
    exact Nat.le_mul_of_pos_right _ (by positivity)
  rw [betaCoefCosT, Nat.cast_add, Nat.cast_sub h1, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- The coefficient of the table mode is within `(2M+3)² 2^63` of the bias, as the other
coefficients on `betaBiasE M` are. -/
theorem natAbs_betaCoefCosT_sub_le (N M lit a m : ℕ) :
    ((betaCoefCosT N M lit a m : ℤ) - betaBiasE M).natAbs ≤ (2 * M + 3) ^ 2 * 2 ^ 63 := by
  apply natAbs_le_of_abs_le
  push_cast
  rw [betaCoefCosT_sub N M lit a m, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
  have h1 := abs_betaModesOf_le N lit a 0 (2 * m)
  have h2 : (1 : ℝ) ≤ ((2 * M + 3 : ℕ) : ℝ) ^ 2 := by
    have : 1 ≤ (2 * M + 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  push_cast at h2
  nlinarith

/-- **The table mode from one word.** If the stored modes of the node `a` are within `ε` of
the exact modes at `β`, then `cos (2mβ)` is within `ε` of `betaCoefCosT` without its bias over
`2^62`, for every `M` and `m`. -/
theorem abs_cos_two_mul_sub_le {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (M m : ℕ) :
    |Real.cos (2 * (m : ℝ) * β) - ((betaCoefCosT N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      ε := by
  rw [decode_div (betaCoefCosT_sub N M lit a m), cos_two_mul_eq_trigModes, abs_sub_comm]
  exact hmodes 0 (2 * m)

/-! ### At a node of a mesh with sound words -/

/-- `sin ((2m+2)β)` at the node `a` of a mesh with sound words is within `2⁻⁶²` of
`betaCoefSinE` without its bias over `2^62`, for every `M` and `m`. -/
theorem abs_evenMode_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a M m : ℕ) :
    |evenMode m (betaNode N a) - ((betaCoefSinE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      1 / 2 ^ 62 :=
  abs_evenMode_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) M m

/-- `(2m+2) cos ((2m+2)β)` at the node `a` of a mesh with sound words is within
`(2m+2) 2⁻⁶²` of `betaCoefDCosE` without its bias over `2^62`, for `m ≤ M`. -/
theorem abs_evenModeDeriv_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a : ℕ) {M m : ℕ} (hm : m ≤ M) :
    |evenModeDeriv m (betaNode N a) -
        ((betaCoefDCosE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) / 2 ^ 62 :=
  (abs_evenModeDeriv_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) hm).trans_eq
    (mul_one_div _ _)

/-- `-(2m+2)² sin ((2m+2)β)` at the node `a` of a mesh with sound words is within
`(2m+2)² 2⁻⁶²` of `betaCoefDDSinE` without its bias over `2^62`, for `m ≤ M`. -/
theorem abs_evenModeDeriv2_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a : ℕ) {M m : ℕ} (hm : m ≤ M) :
    |evenModeDeriv2 m (betaNode N a) -
        ((betaCoefDDSinE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) ^ 2 / 2 ^ 62 :=
  (abs_evenModeDeriv2_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) hm).trans_eq
    (mul_one_div _ _)

/-- `2 ∑_{i ≤ m} cos ((2i+1)β)` at the node `a` of a mesh with sound words is within
`(2m+2) 2⁻⁶²` of `betaCoefQE` without its bias over `2^62`, for `M < 2^14` and `m ≤ M`. -/
theorem abs_evenModeQuot_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a : ℕ) {M : ℕ} (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) :
    |evenModeQuot m (betaNode N a) - ((betaCoefQE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) / 2 ^ 62 :=
  (abs_evenModeQuot_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) hM
    hm).trans_eq (mul_one_div _ _)

/-- `sin ((2m+1)β)` at the node `a` of a mesh with sound words is within `2⁻⁶²` of
`betaCoefSin` without its bias over `2^62`, for every `M` and `m`. -/
theorem abs_sinMode_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a M m : ℕ) :
    |sinMode m (betaNode N a) - ((betaCoefSin N M lit a m : ℝ) - betaBias M) / 2 ^ 62| ≤
      1 / 2 ^ 62 :=
  abs_sinMode_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) M m

/-- `(2m+1) cos ((2m+1)β)` at the node `a` of a mesh with sound words is within
`(2m+1) 2⁻⁶²` of `betaCoefDCos` without its bias over `2^62`, for `m ≤ M`. -/
theorem abs_sinModeDeriv_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a : ℕ) {M m : ℕ} (hm : m ≤ M) :
    |sinModeDeriv m (betaNode N a) - ((betaCoefDCos N M lit a m : ℝ) - betaBias M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) / 2 ^ 62 :=
  (abs_sinModeDeriv_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) hm).trans_eq
    (mul_one_div _ _)

/-- `cos ((2m+1)β)` at the node `a` of a mesh with sound words is within `2⁻⁶²` of
`betaCoefCosO` without its bias over `2^62`, for every `M` and `m`. -/
theorem abs_pressMode_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a M m : ℕ) :
    |pressMode m (betaNode N a) - ((betaCoefCosO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      1 / 2 ^ 62 :=
  abs_pressMode_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) M m

/-- `-(2m+1) sin ((2m+1)β)` at the node `a` of a mesh with sound words is within
`(2m+1) 2⁻⁶²` of `betaCoefDSinNegO` without its bias over `2^62`, for `m ≤ M`. -/
theorem abs_pressModeDeriv_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a : ℕ) {M m : ℕ} (hm : m ≤ M) :
    |pressModeDeriv m (betaNode N a) -
        ((betaCoefDSinNegO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) / 2 ^ 62 :=
  (abs_pressModeDeriv_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) hm).trans_eq
    (mul_one_div _ _)

/-- `cosQuotMode m β`, which extends `cos ((2m+1)β) / cos β`, at the node `a` of a mesh with
sound words is within `(2m+1) 2⁻⁶²` of `betaCoefDCO` without its bias over `2^62`, for
`M < 2^14` and `m ≤ M`. -/
theorem abs_cosQuotMode_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a : ℕ) {M : ℕ} (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) :
    |cosQuotMode m (betaNode N a) - ((betaCoefDCO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) / 2 ^ 62 :=
  (abs_cosQuotMode_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) hM
    hm).trans_eq (mul_one_div _ _)

/-- `cosQuotModeDeriv m β` at the node `a` of a mesh with sound words is within
`2m(m+1) 2⁻⁶²` of the form `divCosModes (derivModes ·)` of the stored modes at the cosine of
the frequency `2m+1`. -/
theorem abs_cosQuotModeDeriv_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a m : ℕ) :
    |cosQuotModeDeriv m (betaNode N a) -
        divCosModes (derivModes (betaModesOf N lit a)) 0 (2 * m + 1)| ≤
      2 * (m : ℝ) * ((m : ℝ) + 1) / 2 ^ 62 :=
  (abs_cosQuotModeDeriv_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) m).trans_eq
    (mul_one_div _ _)

/-- `cos (2mβ)` at the node `a` of a mesh with sound words is within `2⁻⁶²` of `betaCoefCosT`
without its bias over `2^62`, for every `M` and `m`. -/
theorem abs_cos_two_mul_node_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a M m : ℕ) :
    |Real.cos (2 * (m : ℝ) * betaNode N a) -
        ((betaCoefCosT N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤ 1 / 2 ^ 62 :=
  abs_cos_two_mul_sub_le (abs_betaModesOf_sub_trigModes_betaNode_le hN hlit a) M m

/-! ### The two node constants -/

/-- `sin β` at the node `a` of a mesh with sound words is within `2⁻⁶²` of the word `sinWord`
without its offset `2^63` over `2^62`: level 8's `abs_sin_sub_sinWord` at `betaNode N a`. -/
theorem abs_sin_betaNode_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) :
    |Real.sin (betaNode N a) - (((sinWord N lit a : ℤ) - 2 ^ 63 : ℤ) : ℝ) / 2 ^ 62| ≤
      1 / 2 ^ 62 :=
  abs_sin_sub_sinWord hN hlit a

/-- `cos β` at the node `a` of a mesh with sound words is within `2⁻⁶²` of the word `cosWord`
without its offset `2^63` over `2^62`: level 8's `abs_cos_sub_cosWord` at `betaNode N a`. -/
theorem abs_cos_betaNode_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) :
    |Real.cos (betaNode N a) - (((cosWord N lit a : ℤ) - 2 ^ 63 : ℤ) : ℝ) / 2 ^ 62| ≤
      1 / 2 ^ 62 :=
  abs_cos_sub_cosWord hN hlit a

/-! ### Level 8's coefficients with the small biases -/

/-- `sin ((2m+2)β)` at the node `a` of a mesh with sound words is within `2⁻⁶²` of level 8's
`betaSinCoef` without its bias `2^63` over `2^62`, for every `m`. -/
theorem abs_evenMode_node_sub_betaSinCoef_le {N lit : ℕ} (hN : 0 < N)
    (hlit : WordsSound N lit) (a m : ℕ) :
    |evenMode m (betaNode N a) -
        ((betaSinCoef N lit a m : ℤ) - ((2 ^ 63 : ℕ) : ℤ) : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 62 := by
  rw [betaSinCoef_sub, mul_div_cancel_left₀ _ (by positivity), evenMode_eq_trigModes]
  exact (abs_sinPart_sub_le hN hlit a m).trans_eq (one_mul _)

/-- `(2m+2) cos ((2m+2)β)` at the node `a` of a mesh with sound words is within
`(2m+2) 2⁻⁶²` of level 8's `betaDSinCoef` without its bias `(2M+2) 2^63` over `2^62`, for
`m ≤ M`. -/
theorem abs_evenModeDeriv_node_sub_betaDSinCoef_le {N M lit : ℕ} (hN : 0 < N)
    (hlit : WordsSound N lit) (a : ℕ) {m : ℕ} (hm : m ≤ M) :
    |evenModeDeriv m (betaNode N a) -
        ((betaDSinCoef N M lit a m : ℤ) - (((2 * M + 2) * 2 ^ 63 : ℕ) : ℤ) : ℝ) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) / 2 ^ 62 := by
  have e : evenModeDeriv m (betaNode N a) = dsinPart (trigModes (betaNode N a)) m := by
    have hk : ((2 * m + 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by push_cast; ring
    change (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * betaNode N a) =
      (2 * (m : ℝ) + 2) * Real.cos (((2 * m + 2 : ℕ) : ℝ) * betaNode N a)
    rw [hk]
  rw [betaDSinCoef_sub hm, mul_div_cancel_left₀ _ (by positivity), e]
  exact (abs_dsinPart_sub_le hN hlit a m).trans_eq (mul_one_div _ _)

end NavierStokes.Nonuniqueness.Exact.InverseResidual
