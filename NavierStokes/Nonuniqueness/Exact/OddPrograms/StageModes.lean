/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageModes
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageWeights
public import NavierStokes.Nonuniqueness.Determinant.ResidualPressure
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeFormBoundsBelow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The mode families of the first stages of a stored odd field

## Motivation

A first stage of the row program of the residual of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5) sums data rows against natural numbers that stand for a
family of functions of `β` at a node. The numbers are formed from stored words of `cos (kβ)`
and `sin (kβ)`. At a node off a mesh a literal holds these words for the frequencies up to a
bound only. The polar array of such a field is not stored, so its first stage sums the radial
rows against the numbers `stencilCoef`. The radial rows carry two families in one sum, with
the numbers `mergedCoef`. Which families do these numbers stand for, how far are they from
them when only the words up to the frequency `2M + 3` are sound, and is the sum of the radial
rows against the stencil the sum that the polar array gives?

## The idea

A stored odd field with `M` radial modes has two families of modes: `sin ((2m+2)β)` in the
columns `l ≥ 1`, the swirl and the pressure, and `cos ((2m+1)β)` in column `0`. Each family
enters with its value, two derivatives, its quotient by `sin β` and its quotient by `cos β`:
ten functions of `β` for each `m`. Each is a fixed form of the exact modes, and its number is
the same form of the stored modes (the decodings `betaCoefSinE_sub` to `betaCoefDCO_sub`). A
form at `m ≤ M` reads frequencies up to `2M + 2`, so a bound `ε` for the stored modes up to
`2M + 3` gives the distance `w_m ε` of each function from its number, with the sum `w_m` of the
weights of the form (`ModeFormBoundsBelow.lean`).

The polar array is `-1/μ_l` times the divergence stencil of the radial column `l`, with
`μ_l = (2l+1)(2l+2)`. The stencil is defined by its columns, so the sum of its rows against any
sequence `κ` is the sum of the radial column against the transposed stencil of `κ`. Four times
the transposed stencil is `6 κ_m + (2m+2) κ_(m+1) - 2m κ_(m-1)` in column `0` and
`6 κ_m + (2m+3) κ_(m+1) - (2m+1) κ_(m-1)` in the other columns, where the last term is absent
at `m = 0`. No trigonometry enters.

A transposed stencil `w₀ κ_i + wp i κ_(i+1) - wm i κ_(i-1)` is linear with natural weights. If
each `κ_m(β)` is within `ω_m 2⁻⁶²` of its number less the bias, over `2^62`, the stencil of the
family is within the stencil of the weights `ω`, with all signs `+`, of the stencil of the
numbers. The stencil of biased numbers `c_m = α + x_m` is `(w₀ + wp i - wm i) α` plus the
stencil of the `x_m`. So if `w₀ + wp i - wm i = b` for all `i`, the natural number
`stencilCoef`, which adds a pad to keep the subtraction in `ℕ`, has the one bias `b α + pad`.

A merged sum over `2M` terms takes the first family for `k < M` and the second one, at the
index `k - M`, after that. Bounds for the two families give the bound for the merged family
term by term.

## Main results

* `pressModeQuot_eq_divCosModes` (all `m`, `β`): the quotient of `sin ((2m+2)β)` by `cos β` as
  a form of the exact modes.
* `abs_evenMode_sub_betaCoefSinE_le`, `abs_evenModeDeriv_sub_betaCoefDCosE_le`,
  `abs_evenModeDeriv2_sub_betaCoefDDSinE_le`, `abs_evenModeQuot_sub_betaCoefQE_le`,
  `abs_pressModeQuot_sub_betaCoefDE_le` (every mesh, literal and node, every `β` at which the
  stored modes up to the frequency `2M + 3` are within `ε`, all `m ≤ M`; the quotients ask for
  `M < 2^14`): the five functions of the family `sin ((2m+2)β)` against their numbers, with
  the weights `1`, `2m+2`, `(2m+2)²`, `2m+2`, `2m+2`.
* `abs_cosMode_sub_betaCoefCosO_le`, `abs_cosModeDeriv_sub_betaCoefDSinNegO_le`,
  `abs_cosModeDeriv2_sub_betaCoefDDCosNegO_le`, `abs_originQuotientMode_sub_betaCoefQO_le`,
  `abs_oddCosineQuotient_sub_betaCoefDCO_le` (the same scope): the five functions of the
  family `cos ((2m+1)β)` against their numbers, with the weights `1`, `2m+1`, `(2m+1)²`,
  `2M+4`, `2m+1`.
* `stencilCoef_eq` (all weights and numbers), `cast_stencilCoef_sub` (those for which the
  subtraction does not truncate): the number of the stencil with the operations of `ℕ`, and
  without its bias as a real number.
* `stencilMode` (definition, all weights and families): the transposed stencil of a family;
  `cast_stencilWeight`: the stencil of natural weights `stencilWeight` (`StageWeights.lean`)
  as a real number.
* `abs_stencilMode_sub_le`, `abs_stencilMode_le` (all weights, all families, all `β`): the
  stencil of a family near a sequence, and its size.
* `abs_stencilMode_sub_stencilCoef_le`, `modesNear_stencilMode` (all weights with
  `w₀ + wp i = b + wm i`, all families near their numbers): the stencil of a family against
  `stencilCoef`, at one row and as a record `ModesNear`.
* `polTransposed_eq_stencilCoef`, `profTransposed_eq_stencilMode` (all numbers and families):
  the stencil of a profile is the case `w₀ = 3`, `wp i = i + 1`, `wm i = i`.
* `sum_divergenceCoefficients_mul` (all columns of coefficients, all `l`, all sequences): the
  divergence stencil moved to the other factor.
* `polarUpper`, `polarLower`, `four_mul_angularEigenvalue_mul_sum_overwrittenPolar_mul`,
  `four_mul_angularEigenvalue_mul_sum_overwrittenPolar_mul_mode` (all stored odd fields, all
  columns, all sequences and families): `4 μ_l` times the polar column sum against a family is
  minus the radial column sum against its transposed stencil.
* `mergedMode`, `modesNear_mergedMode` (all pairs of families with words and weights): the
  family of a merged sum and its record `ModesNear`.

## Relations

The ten functions are `EvenResidual.evenMode`, `evenModeDeriv`, `evenModeDeriv2`,
`evenModeQuot` (`EvenResidual/FieldRows.lean`), `Determinant.pressModeQuot`
(`Determinant/ResidualPressure.lean`), `FiniteRank.cosMode`, `cosModeDeriv`
(`Profile/FiniteRank/Odd/RowForms.lean`), `Determinant.cosModeDeriv2`
(`Determinant/FieldLaurent.lean`), `EigenResidual.originQuotientMode`
(`ExactCert/EigenResidual/ExactVars.lean`) and SymLean's `CAS.Analysis.oddCosineQuotient`; none
is new. Their numbers and decodings are `EigenResidual.betaCoefSinE` to `betaCoefDCO` with
`betaCoefSinE_sub` to `betaCoefDCO_sub` (`ExactCert/EigenResidual/BetaCoefficients.lean`). The
forms of the exact modes are `InverseResidual.evenMode_eq_trigModes` to
`evenModeQuot_eq_divSinModes` (`Exact/InverseResidual/NodeModes.lean`),
`EigenResidual.cosMode_eq_trigModes` to `originQuotientMode_eq_divSinOfCosModes`
(`ExactCert/EigenResidual/FirstScalars.lean`) and the staged
`TrigPoly2.oddCosineQuotient_eq_divCosModes`. The changes of the forms with the modes up to a
frequency are the staged `TrigPoly2.abs_derivModes_zero_sub_le_of_le` to
`abs_divSinOfCosModes_odd_sub_le_of_le`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/ModeFormBoundsBelow.lean`).
`InverseResidual.abs_evenModeDeriv_sub_le`, `abs_evenModeDeriv2_sub_le`,
`abs_evenModeQuot_sub_le`, `abs_pressModeDeriv_sub_le` and `abs_cosQuotMode_sub_le`
(`NodeModes.lean`) ask for stored modes close at every frequency and are cases: an `example`
derives each. `abs_evenMode_sub_le` and `abs_pressMode_sub_le` are cases for `m ≤ M`.

`stencilCoef`, `mergedCoef` (`StencilPrograms.lean`), `stencilWeight` (`StageWeights.lean`).
The bounds have the form of the
hypothesis `hκ` of `InverseResidual.abs_stageEntry_div_sub_sum_fin_le`
(`Exact/InverseResidual/StageSound.lean`) and of the field `near` of
`InverseResidual.ModesNear` (`Exact/InverseResidual/OperatorStageModes.lean`). The even program
has the stencil of a profile: `InverseResidual.polTransposed`
(`Exact/InverseResidual/OperatorRowPrograms.lean`), `profTransposed`,
`abs_profTransposed_sub_le`, `cast_transposed_coef_sub`, `sum_profPolarStencil_mul`
(`Exact/InverseResidual/PolarTransposed.lean`); an `example` derives
`abs_profTransposed_sub_le` from `abs_stencilMode_sub_le`. The polar array is
`Eigenpair.CandidateCoefficients.overwrittenPolar` (`Profile/Eigenpair/Candidate.lean`), made
of `Eigenpair.divergenceCoefficients`, `divergenceColumn`, `upperCoefficient`,
`lowerCoefficient` (`Profile/Eigenpair/RadialReconstruction.lean`).
`CandidateCoefficients.columnValue_one_eq` with `four_mul_radialDivergence_radialMode`
(`Exact/OddFields/ColumnSums.lean`) is the case of the family `radialMode l` of the values,
where the transposed stencil is the divergence of a mode. The entries of the polar array as a
stencil of the radial column are `EigenResidual.overwrittenPolar_zero` and
`overwrittenPolar_of_ne_zero` (`ExactCert/EigenResidual/FirstPolarData.lean`,
`LaterPolarData.lean`); they are not used here.

## What stays open

That the stored modes of a literal are within `ε` of the exact modes up to the frequency
`2M + 3` is a hypothesis: at a node of a mesh with sound words it holds for every frequency
(`InverseResidual.abs_betaModesOf_sub_trigModes_betaNode_le`), and for a node off a mesh
nothing is proved here. The sizes of the ten functions, which a record `ModesNear` asks next to
the distances, are not collected here. The weight `2M + 4` of the quotient by `sin β` of
column `0` is not the smallest one.

That the subtraction of `stencilCoef` does not truncate is a hypothesis of the statements
about it. `mul_lower_le_add_pad` reduces it to the sizes of the numbers and of the lower
weights for the pad `2 α K`. No program is mentioned here: the numbers of the polar stage of a
program are an instance.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open Finset
open PDE.Analysis.TrigPoly2 (trigModes derivModes divSinModes divCosModes divSinOfCosModes
  divCosModes_even oddCosineQuotient_eq_divCosModes abs_derivModes_zero_sub_le_of_le
  abs_derivModes_one_sub_le_of_le abs_derivModes_derivModes_zero_sub_le_of_le
  abs_derivModes_derivModes_one_sub_le_of_le abs_divSinModes_even_sub_le_of_le
  abs_divCosModes_odd_sub_le_of_le abs_divCosModes_even_sub_le_of_le
  abs_divSinOfCosModes_odd_sub_le_of_le)
open CAS.Analysis (oddCosineQuotient)
open NavierStokes.SpectralProfile (lowerRadialIndex betaModesOf)
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients angularEigenvalue
  divergenceColumn divergenceCoefficients upperCoefficient lowerCoefficient radialMode
  radialEvaluation)
open NavierStokes.Nonuniqueness.FiniteRank (cosMode cosModeDeriv)
open NavierStokes.Nonuniqueness.Determinant (cosModeDeriv2 pressModeQuot)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv evenModeDeriv2 evenModeQuot)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefSinE betaCoefDCosE
  betaCoefDDSinE betaCoefQE betaCoefDE betaCoefCosO betaCoefDSinNegO betaCoefDDCosNegO
  betaCoefQO betaCoefDCO betaCoefSinE_sub betaCoefDCosE_sub betaCoefDDSinE_sub betaCoefQE_sub
  betaCoefDE_sub betaCoefCosO_sub betaCoefDSinNegO_sub betaCoefDDCosNegO_sub betaCoefQO_sub
  betaCoefDCO_sub originQuotientMode cosMode_eq_trigModes cosModeDeriv_eq_derivModes
  cosModeDeriv2_eq_derivModes originQuotientMode_eq_divSinOfCosModes)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (ModesNear polTransposed profTransposed
  abs_profTransposed_sub_le decode_div evenMode_eq_trigModes evenModeDeriv_eq_derivModes
  evenModeDeriv2_eq_derivModes evenModeQuot_eq_divSinModes cosQuotMode_eq_divCosModes)

/-! ### The ten families at a node whose words are stored up to a frequency -/

/-- The quotient `sin ((2m+2)β) / cos β`, which is `2 ∑_{k ≤ m} (-1)^(m-k) sin ((2k+1)β)`, is
the quotient form by the cosine of the exact modes at the sine of the frequency `2m+2`, for
every `m` and `β`. -/
theorem pressModeQuot_eq_divCosModes (m : ℕ) (β : ℝ) :
    pressModeQuot m β = divCosModes (trigModes β) 1 (2 * m + 2) := by
  rw [pressModeQuot, show 2 * m + 2 = 2 * (m + 1) by ring, divCosModes_even]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  change 2 * (-1 : ℝ) ^ (m - k) * Real.sin ((2 * (k : ℝ) + 1) * β) =
    2 * (-1 : ℝ) ^ (m + 1 - 1 - k) * Real.sin (((2 * k + 1 : ℕ) : ℝ) * β)
  rw [hk, Nat.add_sub_cancel]

section Families

variable {N M lit a : ℕ} {β ε : ℝ}

/-! #### The columns `l ≥ 1`, the swirl and the pressure: `sin ((2m+2)β)` -/

/-- **The later family, value.** If the stored modes of the node `a` are within `ε` of the
exact modes at `β` for the frequencies up to `2M + 3`, then `sin ((2m+2)β)` is within `ε` of
`betaCoefSinE` without its bias over `2^62`, for `m ≤ M`. For every mesh, literal and node.
`InverseResidual.abs_evenMode_sub_le` asks for all frequencies and then has no bound on `m`:
for `m > M` the word of the frequency `2m + 2` is above `2M + 3`. -/
theorem abs_evenMode_sub_betaCoefSinE_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {m : ℕ} (hm : m ≤ M) :
    |evenMode m β - ((betaCoefSinE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤ ε := by
  rw [decode_div (betaCoefSinE_sub m a), evenMode_eq_trigModes, abs_sub_comm]
  exact hmodes 1 (2 * m + 2) (by omega)

/-- **The later family, derivative.** If the stored modes of the node `a` are within `ε` of
the exact modes at `β` for the frequencies up to `2M + 3`, then `(2m+2) cos ((2m+2)β)` is
within `(2m+2) ε` of `betaCoefDCosE` without its bias over `2^62`, for `m ≤ M`. For every
mesh, literal and node. `InverseResidual.abs_evenModeDeriv_sub_le` is the case in which the
stored modes are close at every frequency. -/
theorem abs_evenModeDeriv_sub_betaCoefDCosE_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {m : ℕ} (hm : m ≤ M) :
    |evenModeDeriv m β - ((betaCoefDCosE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) * ε := by
  rw [decode_div (betaCoefDCosE_sub hm a), evenModeDeriv_eq_derivModes, abs_sub_comm]
  exact (abs_derivModes_one_sub_le_of_le hmodes (show 2 * m + 2 ≤ 2 * M + 3 by omega)).trans_eq
    (by push_cast; ring)

/-- **The later family, second derivative.** If the stored modes of the node `a` are within
`ε` of the exact modes at `β` for the frequencies up to `2M + 3`, then
`-(2m+2)² sin ((2m+2)β)` is within `(2m+2)² ε` of `betaCoefDDSinE` without its bias over
`2^62`, for `m ≤ M`. For every mesh, literal and node.
`InverseResidual.abs_evenModeDeriv2_sub_le` is the case in which the stored modes are close at
every frequency. -/
theorem abs_evenModeDeriv2_sub_betaCoefDDSinE_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {m : ℕ} (hm : m ≤ M) :
    |evenModeDeriv2 m β - ((betaCoefDDSinE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) ^ 2 * ε := by
  rw [decode_div (betaCoefDDSinE_sub hm a), evenModeDeriv2_eq_derivModes, abs_sub_comm]
  exact (abs_derivModes_derivModes_one_sub_le_of_le hmodes
    (show 2 * m + 2 ≤ 2 * M + 3 by omega)).trans_eq (by push_cast; ring)

/-- **The later family, quotient by `sin β`.** If the stored modes of the node `a` are within
`ε` of the exact modes at `β` for the frequencies up to `2M + 3`, then
`2 ∑_{i ≤ m} cos ((2i+1)β)` is within `(2m+2) ε` of `betaCoefQE` without its bias over `2^62`,
for `M < 2^14` and `m ≤ M`. For every mesh, literal and node.
`InverseResidual.abs_evenModeQuot_sub_le` is the case in which the stored modes are close at
every frequency. -/
theorem abs_evenModeQuot_sub_betaCoefQE_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) :
    |evenModeQuot m β - ((betaCoefQE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) * ε := by
  rw [decode_div (betaCoefQE_sub hM hm a), evenModeQuot_eq_divSinModes, abs_sub_comm]
  have h := abs_divSinModes_even_sub_le_of_le hmodes (j := m + 1) (by omega)
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at h
  exact h.trans_eq (by push_cast; ring)

/-- **The later family, quotient by `cos β`.** If the stored modes of the node `a` are within
`ε` of the exact modes at `β` for the frequencies up to `2M + 3`, then
`2 ∑_{k ≤ m} (-1)^(m-k) sin ((2k+1)β)`, which extends `sin ((2m+2)β) / cos β`, is within
`(2m+2) ε` of `betaCoefDE` without its bias over `2^62`, for `M < 2^14` and `m ≤ M`. For every
mesh, literal and node. -/
theorem abs_pressModeQuot_sub_betaCoefDE_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) :
    |pressModeQuot m β - ((betaCoefDE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 2) * ε := by
  rw [decode_div (betaCoefDE_sub hM hm a), pressModeQuot_eq_divCosModes, abs_sub_comm]
  have h := abs_divCosModes_even_sub_le_of_le hmodes 1 (j := m + 1) (by omega)
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at h
  exact h.trans_eq (by push_cast; ring)

/-! #### Column `0`: `cos ((2m+1)β)` -/

/-- **The first family, value.** If the stored modes of the node `a` are within `ε` of the
exact modes at `β` for the frequencies up to `2M + 3`, then `cos ((2m+1)β)` is within `ε` of
`betaCoefCosO` without its bias over `2^62`, for `m ≤ M`. For every mesh, literal and node.
`InverseResidual.abs_pressMode_sub_le`, for the same function under the name
`EvenResidual.pressMode`, asks for all frequencies and then has no bound on `m`. -/
theorem abs_cosMode_sub_betaCoefCosO_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {m : ℕ} (hm : m ≤ M) :
    |cosMode m β - ((betaCoefCosO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤ ε := by
  rw [decode_div (betaCoefCosO_sub m a), cosMode_eq_trigModes, abs_sub_comm]
  exact hmodes 0 (2 * m + 1) (by omega)

/-- **The first family, derivative.** If the stored modes of the node `a` are within `ε` of
the exact modes at `β` for the frequencies up to `2M + 3`, then `-(2m+1) sin ((2m+1)β)` is
within `(2m+1) ε` of `betaCoefDSinNegO` without its bias over `2^62`, for `m ≤ M`. For every
mesh, literal and node. `InverseResidual.abs_pressModeDeriv_sub_le`, for the same function
under the name `EvenResidual.pressModeDeriv`, is the case in which the stored modes are close
at every frequency. -/
theorem abs_cosModeDeriv_sub_betaCoefDSinNegO_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {m : ℕ} (hm : m ≤ M) :
    |cosModeDeriv m β - ((betaCoefDSinNegO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) * ε := by
  rw [decode_div (betaCoefDSinNegO_sub hm a), cosModeDeriv_eq_derivModes, abs_sub_comm]
  exact (abs_derivModes_zero_sub_le_of_le hmodes (show 2 * m + 1 ≤ 2 * M + 3 by omega)).trans_eq
    (by push_cast; ring)

/-- **The first family, second derivative.** If the stored modes of the node `a` are within
`ε` of the exact modes at `β` for the frequencies up to `2M + 3`, then
`-(2m+1)² cos ((2m+1)β)` is within `(2m+1)² ε` of `betaCoefDDCosNegO` without its bias over
`2^62`, for `m ≤ M`. For every mesh, literal and node. -/
theorem abs_cosModeDeriv2_sub_betaCoefDDCosNegO_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {m : ℕ} (hm : m ≤ M) :
    |cosModeDeriv2 m β - ((betaCoefDDCosNegO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) ^ 2 * ε := by
  rw [decode_div (betaCoefDDCosNegO_sub hm a), cosModeDeriv2_eq_derivModes, abs_sub_comm]
  exact (abs_derivModes_derivModes_zero_sub_le_of_le hmodes
    (show 2 * m + 1 ≤ 2 * M + 3 by omega)).trans_eq (by push_cast; ring)

/-- **The first family, quotient by `sin β`.** If the stored modes of the node `a` are within
`ε` of the exact modes at `β` for the frequencies up to `2M + 3`, then
`originQuotientMode M m β`, which is `2 ∑_{m < i ≤ M+1} sin (2iβ)` and extends
`(cos ((2m+1)β) - cos ((2M+3)β)) / sin β`, is within `(2M+4) ε` of `betaCoefQO` without its
bias over `2^62`, for `M < 2^14` and `m ≤ M`. For every mesh, literal and node. The weight is
that of `TrigPoly2.abs_divSinOfCosModes_odd_sub_le`, which counts all `M + 2` terms of the
table; the sum has `M + 1 - m` terms. -/
theorem abs_originQuotientMode_sub_betaCoefQO_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) :
    |originQuotientMode M m β - ((betaCoefQO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (M : ℝ) + 4) * ε := by
  rw [decode_div (betaCoefQO_sub hM hm a),
    originQuotientMode_eq_divSinOfCosModes (Nat.le_succ_of_le hm), abs_sub_comm]
  exact (abs_divSinOfCosModes_odd_sub_le_of_le hmodes (K := M + 1) (by omega) m).trans_eq
    (by push_cast; ring)

/-- **The first family, quotient by `cos β`.** If the stored modes of the node `a` are within
`ε` of the exact modes at `β` for the frequencies up to `2M + 3`, then
`oddCosineQuotient m β`, which extends `cos ((2m+1)β) / cos β`, is within `(2m+1) ε` of
`betaCoefDCO` without its bias over `2^62`, for `M < 2^14` and `m ≤ M`. For every mesh,
literal and node. `InverseResidual.abs_cosQuotMode_sub_le`, for the same function written as
the sum `EvenResidual.cosQuotMode`, is the case in which the stored modes are close at every
frequency. -/
theorem abs_oddCosineQuotient_sub_betaCoefDCO_le
    (hmodes : ∀ (i : Fin 2), ∀ k ≤ 2 * M + 3, |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) :
    |oddCosineQuotient m β - ((betaCoefDCO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      (2 * (m : ℝ) + 1) * ε := by
  rw [decode_div (betaCoefDCO_sub hM hm a), oddCosineQuotient_eq_divCosModes, abs_sub_comm]
  exact (abs_divCosModes_odd_sub_le_of_le hmodes (show 2 * m + 1 ≤ 2 * M + 3 by omega)).trans_eq
    (by push_cast; ring)

end Families

/-! #### The statements for all frequencies as cases -/

/-- `InverseResidual.abs_evenModeDeriv_sub_le` from the statement for the frequencies up to
`2M + 3`. -/
example : type_of% @InverseResidual.abs_evenModeDeriv_sub_le := by
  intro N lit a β ε hmodes M m hm
  exact abs_evenModeDeriv_sub_betaCoefDCosE_le (fun i k _ ↦ hmodes i k) hm

/-- `InverseResidual.abs_evenModeDeriv2_sub_le` from the statement for the frequencies up to
`2M + 3`. -/
example : type_of% @InverseResidual.abs_evenModeDeriv2_sub_le := by
  intro N lit a β ε hmodes M m hm
  exact abs_evenModeDeriv2_sub_betaCoefDDSinE_le (fun i k _ ↦ hmodes i k) hm

/-- `InverseResidual.abs_evenModeQuot_sub_le` from the statement for the frequencies up to
`2M + 3`. -/
example : type_of% @InverseResidual.abs_evenModeQuot_sub_le := by
  intro N lit a β ε hmodes M hM m hm
  exact abs_evenModeQuot_sub_betaCoefQE_le (fun i k _ ↦ hmodes i k) hM hm

/-- `InverseResidual.abs_pressModeDeriv_sub_le` from the statement for the frequencies up to
`2M + 3`: `EvenResidual.pressModeDeriv` and `FiniteRank.cosModeDeriv` unfold to the same
expression. -/
example : type_of% @InverseResidual.abs_pressModeDeriv_sub_le := by
  intro N lit a β ε hmodes M m hm
  exact abs_cosModeDeriv_sub_betaCoefDSinNegO_le (fun i k _ ↦ hmodes i k) hm

/-- `InverseResidual.abs_cosQuotMode_sub_le` from the statement for the frequencies up to
`2M + 3`: the sum `EvenResidual.cosQuotMode` and the recurrence `oddCosineQuotient` are the
same form of the exact modes. -/
example : type_of% @InverseResidual.abs_cosQuotMode_sub_le := by
  intro N lit a β ε hmodes M hM m hm
  rw [cosQuotMode_eq_divCosModes, ← oddCosineQuotient_eq_divCosModes]
  exact abs_oddCosineQuotient_sub_betaCoefDCO_le (fun i k _ ↦ hmodes i k) hM hm

/-- `InverseResidual.abs_evenMode_sub_le` for `m ≤ M` from the statement for the frequencies up
to `2M + 3`. Without the bound on `m` it is not a case: the word of the frequency `2m + 2` is
then above `2M + 3`. -/
example {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {M m : ℕ} (hm : m ≤ M) :
    |evenMode m β - ((betaCoefSinE N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤ ε :=
  abs_evenMode_sub_betaCoefSinE_le (fun i k _ ↦ hmodes i k) hm

/-- `InverseResidual.abs_pressMode_sub_le` for `m ≤ M` from the statement for the frequencies
up to `2M + 3`: `EvenResidual.pressMode` and `FiniteRank.cosMode` unfold to the same
expression. Without the bound on `m` it is not a case. -/
example {N lit a : ℕ} {β ε : ℝ}
    (hmodes : ∀ (i : Fin 2) (k : ℕ), |betaModesOf N lit a i k - trigModes β i k| ≤ ε)
    {M m : ℕ} (hm : m ≤ M) :
    |EvenResidual.pressMode m β - ((betaCoefCosO N M lit a m : ℝ) - betaBiasE M) / 2 ^ 62| ≤
      ε :=
  abs_cosMode_sub_betaCoefCosO_le (fun i k _ ↦ hmodes i k) hm

/-! ### The number of a stencil -/

/-- The number of the transposed stencil with the usual operations of `ℕ`, for all weights,
numbers and indices: `w₀ c_i + wp i c_(i+1) + pad - wm i c_(i-1)`, with `z` in the place of
`c_(i-1)` at `i = 0`. The subtraction is the truncated one. -/
theorem stencilCoef_eq (w₀ : ℕ) (wp wm c : ℕ → ℕ) (z pad i : ℕ) :
    stencilCoef w₀ wp wm c z pad i =
      w₀ * c i + wp i * c (i + 1) + pad - wm i * (if i = 0 then z else c (i - 1)) := by
  change w₀ * c i + wp i * c (i + 1) + pad - wm i * cond (Nat.beq i 0) z (c (i - 1)) = _
  by_cases h : i = 0
  · rw [ite_eq_left h, Nat.beq_eq.mpr h, Bool.cond_true]
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr (fun h' ↦ h (Nat.beq_eq.mp h')), Bool.cond_false]

/-- **The number of a stencil without its bias.** For numbers `c` at the bias `α`, weights with
`w₀ + wp i = b + wm i`, the number `α` in the place of the index `-1`, and a pad for which the
subtraction of natural numbers does not truncate: `stencilCoef` less `b α + pad` is the stencil
`w₀ (c_i - α) + wp i (c_(i+1) - α) - wm i (c_(i-1) - α)` of the numbers less their bias, where
the last term is absent at `i = 0`. `cast_transposed_coef_sub` of the even program is the case
`w₀ = 3`, `wp i = i + 1`, `wm i = i`, `b = 4`, `pad = 2 α N₁`. -/
theorem cast_stencilCoef_sub {w₀ : ℕ} {wp wm c : ℕ → ℕ} {α pad b i : ℕ}
    (hb : w₀ + wp i = b + wm i)
    (hpad : wm i * (if i = 0 then α else c (i - 1)) ≤ w₀ * c i + wp i * c (i + 1) + pad) :
    (stencilCoef w₀ wp wm c α pad i : ℝ) - ((b * α + pad : ℕ) : ℝ) =
      (w₀ : ℝ) * ((c i : ℝ) - α) + (wp i : ℝ) * ((c (i + 1) : ℝ) - α) -
        (wm i : ℝ) * (if i = 0 then 0 else (c (i - 1) : ℝ) - α) := by
  have hbR : (w₀ : ℝ) + (wp i : ℝ) = (b : ℝ) + (wm i : ℝ) := by exact_mod_cast hb
  rw [stencilCoef_eq, Nat.cast_sub hpad]
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
    push_cast
    linear_combination (α : ℝ) * hbR
  · rw [ite_eq_right hi, ite_eq_right hi]
    push_cast
    linear_combination (α : ℝ) * hbR

/-- **A pad that keeps the subtraction of a stencil in `ℕ`.** If the number at the index
`i - 1` is at most twice the bias `α` and the lower weight at `i` is at most `K`, then the pad
`2 α K` is enough, for all other weights and numbers. -/
theorem mul_lower_le_add_pad {w₀ : ℕ} {wp wm c : ℕ → ℕ} {α K i : ℕ}
    (hc : i ≠ 0 → c (i - 1) ≤ 2 * α) (hK : wm i ≤ K) :
    wm i * (if i = 0 then α else c (i - 1)) ≤ w₀ * c i + wp i * c (i + 1) + 2 * α * K := by
  have hx : (if i = 0 then α else c (i - 1)) ≤ 2 * α := by
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      omega
    · rw [ite_eq_right hi]
      exact hc hi
  calc wm i * (if i = 0 then α else c (i - 1)) ≤ K * (2 * α) := Nat.mul_le_mul hK hx
    _ = 2 * α * K := Nat.mul_comm _ _
    _ ≤ w₀ * c i + wp i * c (i + 1) + 2 * α * K := Nat.le_add_left _ _

/-- **The stencil of a profile is a case.** For all numbers `c`, every bias `b`, every `N₁`
and every number `z` in the place of the index `-1`: `polTransposed c b N₁` of the even program
is `stencilCoef` with `w₀ = 3`, `wp i = i + 1`, `wm i = i` and the pad `2 b N₁`. The number `z`
plays no part, because the lower weight vanishes at `i = 0`. -/
theorem polTransposed_eq_stencilCoef (c : ℕ → ℕ) (b N₁ z i : ℕ) :
    polTransposed c b N₁ i = stencilCoef 3 (fun i ↦ i + 1) (fun i ↦ i) c z (2 * b * N₁) i := by
  rw [stencilCoef_eq]
  change 3 * c i + (i + 1) * c (i + 1) + 2 * b * N₁ - i * c (i - 1) = _
  by_cases h : i = 0
  · rw [ite_eq_left h, h, Nat.zero_mul, Nat.zero_mul]
  · rw [ite_eq_right h]

/-! ### The stencil of a family -/

/-- The transposed three-term stencil of a family `κ` of functions of `β`:
`w₀ κ_i + wp i κ_(i+1) - wm i κ_(i-1)`, where the last term is absent at `i = 0`. Summed
against a column of data it is the sum of the family against the stencil of the data. -/
def stencilMode (w₀ : ℕ) (wp wm : ℕ → ℕ) (κ : ℕ → ℝ → ℝ) (i : ℕ) (β : ℝ) : ℝ :=
  (w₀ : ℝ) * κ i β + (wp i : ℝ) * κ (i + 1) β - (wm i : ℝ) * (if i = 0 then 0 else κ (i - 1) β)

/-- The stencil of natural weights as a real number, for all weights. -/
theorem cast_stencilWeight (w₀ : ℕ) (wp wm W : ℕ → ℕ) (i : ℕ) :
    ((stencilWeight w₀ wp wm W i : ℕ) : ℝ) =
      (w₀ : ℝ) * (W i : ℝ) + (wp i : ℝ) * (W (i + 1) : ℝ) +
        (wm i : ℝ) * (if i = 0 then 0 else (W (i - 1) : ℝ)) := by
  rw [stencilWeight, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_zero]

/-- A lower weight that vanishes at `0` makes the case `i = 0` of a stencil superfluous, for
every real number `x` in the place of the term of the index `i - 1`. -/
theorem natCast_mul_ite_eq_mul (wm : ℕ → ℕ) (h0 : wm 0 = 0) (i : ℕ) (x : ℝ) :
    (wm i : ℝ) * (if i = 0 then 0 else x) = (wm i : ℝ) * x := by
  by_cases hi : i = 0
  · rw [ite_eq_left hi, hi, h0, Nat.cast_zero]
    ring
  · rw [ite_eq_right hi]

/-- **The stencil of a family near a sequence.** For all natural weights, every family `κ`,
every `β` and all real sequences `y`, `ε`: if `κ_m(β)` is within `ε_m` of `y_m` at the indices
`i`, `i + 1` and, for `i ≠ 0`, `i - 1`, then the stencil of the family at `i` is within
`w₀ ε_i + wp i ε_(i+1) + wm i ε_(i-1)` of the stencil of `y`, where the terms of the index
`i - 1` are absent at `i = 0`. `abs_profTransposed_sub_le` of the even program is the case
`w₀ = 3`, `wp i = i + 1`, `wm i = i`. -/
theorem abs_stencilMode_sub_le {w₀ : ℕ} {wp wm : ℕ → ℕ} {κ : ℕ → ℝ → ℝ} {β : ℝ} {y ε : ℕ → ℝ}
    {i : ℕ} (h0 : |κ i β - y i| ≤ ε i) (h1 : |κ (i + 1) β - y (i + 1)| ≤ ε (i + 1))
    (h2 : i ≠ 0 → |κ (i - 1) β - y (i - 1)| ≤ ε (i - 1)) :
    |stencilMode w₀ wp wm κ i β -
        ((w₀ : ℝ) * y i + (wp i : ℝ) * y (i + 1) -
          (wm i : ℝ) * (if i = 0 then 0 else y (i - 1)))| ≤
      (w₀ : ℝ) * ε i + (wp i : ℝ) * ε (i + 1) +
        (wm i : ℝ) * (if i = 0 then 0 else ε (i - 1)) := by
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have p0l := mul_le_mul_of_nonneg_left a0.1 (Nat.cast_nonneg w₀ : (0 : ℝ) ≤ w₀)
  have p0u := mul_le_mul_of_nonneg_left a0.2 (Nat.cast_nonneg w₀ : (0 : ℝ) ≤ w₀)
  have p1l := mul_le_mul_of_nonneg_left a1.1 (Nat.cast_nonneg (wp i) : (0 : ℝ) ≤ wp i)
  have p1u := mul_le_mul_of_nonneg_left a1.2 (Nat.cast_nonneg (wp i) : (0 : ℝ) ≤ wp i)
  unfold stencilMode
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, abs_le]
    constructor <;> linarith
  · have a2 := abs_le.mp (h2 hi)
    have p2l := mul_le_mul_of_nonneg_left a2.1 (Nat.cast_nonneg (wm i) : (0 : ℝ) ≤ wm i)
    have p2u := mul_le_mul_of_nonneg_left a2.2 (Nat.cast_nonneg (wm i) : (0 : ℝ) ≤ wm i)
    rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, abs_le]
    constructor <;> linarith

/-- **The size of the stencil of a family.** For all natural weights, every family `κ` and
every `β`: if `|κ_m(β)| ≤ ω_m` at the indices `i`, `i + 1` and, for `i ≠ 0`, `i - 1`, then the
stencil of the family at `i` is at most `w₀ ω_i + wp i ω_(i+1) + wm i ω_(i-1)` in absolute
value, where the last term is absent at `i = 0`. -/
theorem abs_stencilMode_le {w₀ : ℕ} {wp wm : ℕ → ℕ} {κ : ℕ → ℝ → ℝ} {β : ℝ} {ω : ℕ → ℝ} {i : ℕ}
    (h0 : |κ i β| ≤ ω i) (h1 : |κ (i + 1) β| ≤ ω (i + 1))
    (h2 : i ≠ 0 → |κ (i - 1) β| ≤ ω (i - 1)) :
    |stencilMode w₀ wp wm κ i β| ≤
      (w₀ : ℝ) * ω i + (wp i : ℝ) * ω (i + 1) +
        (wm i : ℝ) * (if i = 0 then 0 else ω (i - 1)) := by
  have h := abs_stencilMode_sub_le (w₀ := w₀) (wp := wp) (wm := wm) (κ := κ) (β := β)
    (y := fun _ ↦ 0) (ε := ω) (i := i) (by rw [sub_zero]; exact h0)
    (by rw [sub_zero]; exact h1) fun hi ↦ by
      rw [sub_zero]
      exact h2 hi
  have e : (w₀ : ℝ) * 0 + (wp i : ℝ) * 0 - (wm i : ℝ) * (if i = 0 then (0 : ℝ) else 0) = 0 := by
    rw [ite_self]
    ring
  rw [e, sub_zero] at h
  exact h

/-- **The stencil of a family against the number of the stencil.** Let `κ_m(β)` be within
`ω_m 2⁻⁶²` of `(c_m - α) / 2^62` at the indices `i`, `i + 1` and, for `i ≠ 0`, `i - 1`. Let
`w₀ + wp i = b + wm i`, and let the pad keep the subtraction in `ℕ`. Then the stencil of the
family at `i` is within `(w₀ ω_i + wp i ω_(i+1) + wm i ω_(i-1)) 2⁻⁶²` of
`stencilCoef w₀ wp wm c α pad i` less the bias `b α + pad`, over `2^62`, where the term of the
index `i - 1` is absent at `i = 0`. For all natural weights, numbers and families. The number
`α` stands for the index `-1`: the stencil of the family has no term there. -/
theorem abs_stencilMode_sub_stencilCoef_le {w₀ : ℕ} {wp wm c : ℕ → ℕ} {α pad b i : ℕ}
    {κ : ℕ → ℝ → ℝ} {β : ℝ} {ω : ℕ → ℝ}
    (h0 : |κ i β - ((c i : ℝ) - α) / 2 ^ 62| ≤ ω i / 2 ^ 62)
    (h1 : |κ (i + 1) β - ((c (i + 1) : ℝ) - α) / 2 ^ 62| ≤ ω (i + 1) / 2 ^ 62)
    (h2 : i ≠ 0 → |κ (i - 1) β - ((c (i - 1) : ℝ) - α) / 2 ^ 62| ≤ ω (i - 1) / 2 ^ 62)
    (hb : w₀ + wp i = b + wm i)
    (hpad : wm i * (if i = 0 then α else c (i - 1)) ≤ w₀ * c i + wp i * c (i + 1) + pad) :
    |stencilMode w₀ wp wm κ i β -
        ((stencilCoef w₀ wp wm c α pad i : ℝ) - ((b * α + pad : ℕ) : ℝ)) / 2 ^ 62| ≤
      ((w₀ : ℝ) * ω i + (wp i : ℝ) * ω (i + 1) +
        (wm i : ℝ) * (if i = 0 then 0 else ω (i - 1))) / 2 ^ 62 := by
  have h := abs_stencilMode_sub_le (w₀ := w₀) (wp := wp) (wm := wm) (κ := κ) (β := β)
    (y := fun m ↦ ((c m : ℝ) - α) / 2 ^ 62) (ε := fun m ↦ ω m / 2 ^ 62) (i := i) h0 h1 h2
  have e : ((stencilCoef w₀ wp wm c α pad i : ℝ) - ((b * α + pad : ℕ) : ℝ)) / 2 ^ 62 =
      (w₀ : ℝ) * (((c i : ℝ) - α) / 2 ^ 62) + (wp i : ℝ) * (((c (i + 1) : ℝ) - α) / 2 ^ 62) -
        (wm i : ℝ) * (if i = 0 then 0 else ((c (i - 1) : ℝ) - α) / 2 ^ 62) := by
    rw [cast_stencilCoef_sub hb hpad]
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_left hi]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi]
      ring
  have e' : ((w₀ : ℝ) * ω i + (wp i : ℝ) * ω (i + 1) +
      (wm i : ℝ) * (if i = 0 then 0 else ω (i - 1))) / 2 ^ 62 =
      (w₀ : ℝ) * (ω i / 2 ^ 62) + (wp i : ℝ) * (ω (i + 1) / 2 ^ 62) +
        (wm i : ℝ) * (if i = 0 then 0 else ω (i - 1) / 2 ^ 62) := by
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_left hi]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi]
      ring
  rw [e, e']
  exact h

/-- **The stencil of a family with words and weights is a family with words and weights.** If
the family `κ` has the numbers `c` at the bias `α` and the natural weights `W` on `rows + 1`
rows (`ModesNear`), the weights of the stencil satisfy `w₀ + wp i = b + wm i` for `i < rows`,
and the pad keeps the subtractions in `ℕ`, then the family `stencilMode w₀ wp wm κ` has the
numbers `stencilCoef w₀ wp wm c α pad` at the bias `b α + pad` and the weights
`stencilWeight w₀ wp wm W` on `rows` rows. For all natural weights and families. -/
theorem modesNear_stencilMode {rows : ℕ} {κ : ℕ → ℝ → ℝ} {β : ℝ} {c : ℕ → ℕ} {α : ℕ}
    {W : ℕ → ℕ} (h : ModesNear (rows + 1) κ β c α W) {w₀ b pad : ℕ} {wp wm : ℕ → ℕ}
    (hb : ∀ i < rows, w₀ + wp i = b + wm i)
    (hpad : ∀ i < rows,
      wm i * (if i = 0 then α else c (i - 1)) ≤ w₀ * c i + wp i * c (i + 1) + pad) :
    ModesNear rows (stencilMode w₀ wp wm κ) β (stencilCoef w₀ wp wm c α pad) (b * α + pad)
      (stencilWeight w₀ wp wm W) where
  near := fun i hi ↦ by
    rw [cast_stencilWeight]
    exact abs_stencilMode_sub_stencilCoef_le (ω := fun m ↦ ((W m : ℕ) : ℝ))
      (h.near i (by omega)) (h.near (i + 1) (by omega)) (fun _ ↦ h.near (i - 1) (by omega))
      (hb i hi) (hpad i hi)
  size := fun i hi ↦ by
    rw [cast_stencilWeight]
    exact abs_stencilMode_le (ω := fun m ↦ ((W m : ℕ) : ℝ)) (h.size i (by omega))
      (h.size (i + 1) (by omega)) fun _ ↦ h.size (i - 1) (by omega)

/-- **The transposed stencil of a profile is a case.** For every family `κ`, every index and
every `β`: `profTransposed κ` of the even program is `stencilMode` with `w₀ = 3`,
`wp i = i + 1`, `wm i = i`. The lower weight vanishes at `i = 0`, so the two readings of the
index `-1` agree. -/
theorem profTransposed_eq_stencilMode (κ : ℕ → ℝ → ℝ) (i : ℕ) (β : ℝ) :
    profTransposed κ i β = stencilMode 3 (fun i ↦ i + 1) (fun i ↦ i) κ i β := by
  have h := natCast_mul_ite_eq_mul (fun i ↦ i) rfl i (κ (i - 1) β)
  rw [stencilMode, h, profTransposed]
  push_cast
  ring

/-- `abs_profTransposed_sub_le` of the even program from `abs_stencilMode_sub_le`: the case
`w₀ = 3`, `wp i = i + 1`, `wm i = i`, in which the hypothesis at the index `i - 1` is asked
also for `i = 0`. -/
example : type_of% @abs_profTransposed_sub_le := by
  intro κ β c w i h0 h1 h2
  have h := abs_stencilMode_sub_le (w₀ := 3) (wp := fun i ↦ i + 1) (wm := fun i ↦ i)
    (κ := κ) (β := β) (y := fun m ↦ c m / 2 ^ 62) (ε := fun m ↦ w m / 2 ^ 62) (i := i) h0 h1
    fun _ ↦ h2
  rw [← profTransposed_eq_stencilMode, natCast_mul_ite_eq_mul (fun i ↦ i) rfl,
    natCast_mul_ite_eq_mul (fun i ↦ i) rfl, abs_le] at h
  push_cast at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-! ### The polar array against a family: the transposed divergence stencil -/

/-- The upper weight of four times the divergence stencil of the column `l` of a stored odd
field at the radial index `m`: `2m + 2` in column `0` and `2m + 3` in the other columns. -/
def polarUpper (l m : ℕ) : ℕ := if l = 0 then 2 * m + 2 else 2 * m + 3

/-- The lower weight of four times the divergence stencil of the column `l` of a stored odd
field at the radial index `m`: `2m` in column `0` and `2m + 1` in the other columns. At
`m = 0` the stencil has no lower term, whatever the weight. -/
def polarLower (l m : ℕ) : ℕ := if l = 0 then 2 * m else 2 * m + 1

/-- The upper weights of column `0` are `2m + 2`. -/
theorem polarUpper_zero : polarUpper 0 = fun m ↦ 2 * m + 2 := by
  funext m
  rw [polarUpper, ite_eq_left rfl]

/-- The lower weights of column `0` are `2m`. -/
theorem polarLower_zero : polarLower 0 = fun m ↦ 2 * m := by
  funext m
  rw [polarLower, ite_eq_left rfl]

/-- The upper weights of a column `l ≥ 1` are `2m + 3`. -/
theorem polarUpper_of_ne_zero {l : ℕ} (hl : l ≠ 0) : polarUpper l = fun m ↦ 2 * m + 3 := by
  funext m
  rw [polarUpper, ite_eq_right hl]

/-- The lower weights of a column `l ≥ 1` are `2m + 1`. -/
theorem polarLower_of_ne_zero {l : ℕ} (hl : l ≠ 0) : polarLower l = fun m ↦ 2 * m + 1 := by
  funext m
  rw [polarLower, ite_eq_right hl]

/-- Four times the upper coefficient of the divergence stencil is the natural weight
`polarUpper`, for every column and index. -/
theorem four_mul_upperCoefficient (l m : ℕ) :
    4 * upperCoefficient l m = (polarUpper l m : ℝ) := by
  by_cases hl : l = 0
  · rw [upperCoefficient, polarUpper, ite_eq_left hl, ite_eq_left hl]
    push_cast
    ring
  · rw [upperCoefficient, polarUpper, ite_eq_right hl, ite_eq_right hl]
    push_cast
    ring

/-- Four times the lower coefficient of the divergence stencil times a number `x` is the
natural weight `polarLower` times `x`, and zero at `m = 0`, for every column and index. -/
theorem four_mul_lowerCoefficient_mul (l m : ℕ) (x : ℝ) :
    4 * lowerCoefficient l m * x = (polarLower l m : ℝ) * (if m = 0 then 0 else x) := by
  by_cases hm : m = 0
  · rw [lowerCoefficient, ite_eq_left hm, ite_eq_left hm]
    ring
  · by_cases hl : l = 0
    · rw [lowerCoefficient, polarLower, ite_eq_right hm, ite_eq_left hl, ite_eq_left hl,
        ite_eq_right hm]
      push_cast
      ring
    · rw [lowerCoefficient, polarLower, ite_eq_right hm, ite_eq_right hl, ite_eq_right hl,
        ite_eq_right hm]
      push_cast
      ring

/-- **The divergence stencil moved to the other factor.** For every column `c` of `M`
coefficients, every `l` and every real sequence `κ`: the sum over the `M + 1` rows of the
divergence stencil of `c` against `κ` is the sum over `m < M` of `c_m` times
`3/2 κ_m + u_m κ_(m+1) - d_m κ_(m-1)`, with `u`, `d` the upper and the lower coefficient of the
stencil of the column `l`; `d_0 = 0`. The stencil is a sum of its columns, and a column has
three entries. -/
theorem sum_divergenceCoefficients_mul {M : ℕ} (l : ℕ) (c : Fin M → ℝ) (κ : ℕ → ℝ) :
    ∑ j : Fin (M + 1), divergenceCoefficients l c j * κ j =
      ∑ m : Fin M, c m * (3 / 2 * κ m + upperCoefficient l m * κ ((m : ℕ) + 1) -
        lowerCoefficient l m * κ ((m : ℕ) - 1)) := by
  have hs : ∀ k : Fin (M + 1),
      ∑ j : Fin (M + 1), (Pi.single k (1 : ℝ) : Fin (M + 1) → ℝ) j * κ j = κ k := fun k ↦ by
    rw [sum_eq_single k, Pi.single_eq_same, one_mul]
    · intro j _ hj
      exact mul_eq_zero_of_left (Pi.single_eq_of_ne hj _) _
    · intro h
      exact absurd (mem_univ _) h
  have hcol : ∀ m : Fin M, ∑ j : Fin (M + 1), divergenceColumn l m j * κ j =
      3 / 2 * κ m + upperCoefficient l m * κ ((m : ℕ) + 1) -
        lowerCoefficient l m * κ ((m : ℕ) - 1) := fun m ↦ by
    have hlow : ((lowerRadialIndex m : Fin (M + 1)) : ℕ) = (m : ℕ) - 1 := rfl
    have e : ∀ j : Fin (M + 1), divergenceColumn l m j * κ j =
        3 / 2 * ((Pi.single m.castSucc (1 : ℝ) : Fin (M + 1) → ℝ) j * κ j) +
          upperCoefficient l m * ((Pi.single m.succ (1 : ℝ) : Fin (M + 1) → ℝ) j * κ j) -
          lowerCoefficient l m *
            ((Pi.single (lowerRadialIndex m) (1 : ℝ) : Fin (M + 1) → ℝ) j * κ j) := fun j ↦ by
      simp only [divergenceColumn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [sum_congr rfl fun j _ ↦ e j, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, hs, hs, hs, Fin.val_castSucc, Fin.val_succ, hlow]
  unfold divergenceCoefficients
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← hcol m, mul_sum]
  exact sum_congr rfl fun j _ ↦ mul_assoc _ _ _

variable {M L : ℕ}

/-- **The polar column sum against any sequence is the stencil of the radial column against
it.** For every stored odd field `B`, every column `l` and every real sequence `κ`:
`4 μ_l ∑_m b_(m l) κ_m`, with `b` the overwritten polar array and `μ_l = (2l+1)(2l+2)`, is
minus the sum over `m < M` of the radial coefficient `a_(m l)` times
`6 κ_m + (2m+2) κ_(m+1) - 2m κ_(m-1)` in column `0` and
`6 κ_m + (2m+3) κ_(m+1) - (2m+1) κ_(m-1)` in the other columns. The term of the index `m - 1`
is absent at `m = 0`: there its coefficient in the divergence stencil is zero. No property of
`κ` is used. -/
theorem four_mul_angularEigenvalue_mul_sum_overwrittenPolar_mul (B : CandidateCoefficients M L)
    (l : Fin L) (κ : ℕ → ℝ) :
    4 * angularEigenvalue l * ∑ m : Fin (M + 1), B.overwrittenPolar m l * κ m =
      -∑ m : Fin M, B.radial m l *
        (6 * κ m + (polarUpper l m : ℝ) * κ ((m : ℕ) + 1) -
          (polarLower l m : ℝ) * (if (m : ℕ) = 0 then 0 else κ ((m : ℕ) - 1))) := by
  have hμ : angularEigenvalue l ≠ 0 := by
    unfold angularEigenvalue
    positivity
  have e : ∀ m : Fin (M + 1), B.overwrittenPolar m l * κ m =
      -(angularEigenvalue l)⁻¹ *
        (divergenceCoefficients l (fun k ↦ B.radial k l) m * κ m) := fun m ↦ by
    change (-(angularEigenvalue l)⁻¹ • divergenceCoefficients l (fun k ↦ B.radial k l)) m *
      κ m = _
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h1 : 4 * angularEigenvalue l * ∑ m : Fin (M + 1), B.overwrittenPolar m l * κ m =
      -(4 * ∑ m : Fin (M + 1), divergenceCoefficients l (fun k ↦ B.radial k l) m * κ m) := by
    rw [sum_congr rfl fun m _ ↦ e m, ← mul_sum]
    calc 4 * angularEigenvalue l * (-(angularEigenvalue l)⁻¹ *
          ∑ m : Fin (M + 1), divergenceCoefficients l (fun k ↦ B.radial k l) m * κ m)
        = -(4 * (angularEigenvalue l * (angularEigenvalue l)⁻¹) *
          ∑ m : Fin (M + 1), divergenceCoefficients l (fun k ↦ B.radial k l) m * κ m) := by
          ring
      _ = -(4 * ∑ m : Fin (M + 1),
          divergenceCoefficients l (fun k ↦ B.radial k l) m * κ m) := by
          rw [mul_inv_cancel₀ hμ, mul_one]
  rw [h1, sum_divergenceCoefficients_mul (l : ℕ) (fun k ↦ B.radial k l) κ, neg_inj, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← four_mul_upperCoefficient, ← four_mul_lowerCoefficient_mul]
  ring

/-- **The polar column sum against a family is minus the radial column sum against its
transposed stencil.** For every stored odd field `B`, every column `l`, every family `κ` of
functions of `β` and every `β`: `4 μ_l ∑_m b_(m l) κ_m(β)`, with `b` the overwritten polar
array, is minus `∑_m a_(m l)` times `stencilMode 6 (polarUpper l) (polarLower l) κ` at `m` and
`β`, with `a` the radial array. So a first stage of the radial rows against the numbers of
this stencil stands for `-4 μ_l` times the polar column sum. The family is arbitrary: the
value, a derivative or a quotient of the modes of the column. -/
theorem four_mul_angularEigenvalue_mul_sum_overwrittenPolar_mul_mode
    (B : CandidateCoefficients M L) (l : Fin L) (κ : ℕ → ℝ → ℝ) (β : ℝ) :
    4 * angularEigenvalue l * ∑ m : Fin (M + 1), B.overwrittenPolar m l * κ m β =
      -∑ m : Fin M, B.radial m l * stencilMode 6 (polarUpper l) (polarLower l) κ m β := by
  have h := four_mul_angularEigenvalue_mul_sum_overwrittenPolar_mul B l fun m ↦ κ m β
  simp only [stencilMode, Nat.cast_ofNat]
  exact h

/-- The case of the values: for the family `radialMode l` of the modes of the column `l`, the
polar column sum `radialEvaluation (M + 1) l β` of the overwritten polar array, which is
`CandidateCoefficients.columnValue 1 l β`, is the stencil form. With
`four_mul_radialDivergence_radialMode` the stencil of this family is four times the divergence
of a mode, which gives `CandidateCoefficients.columnValue_one_eq`. -/
example (B : CandidateCoefficients M L) (l : Fin L) (β : ℝ) :
    4 * angularEigenvalue l * radialEvaluation (M + 1) l β (fun m ↦ B.overwrittenPolar m l) =
      -∑ m : Fin M, B.radial m l *
        stencilMode 6 (polarUpper l) (polarLower l) (radialMode l) m β :=
  four_mul_angularEigenvalue_mul_sum_overwrittenPolar_mul_mode B l (radialMode l) β

/-! ### The merged family of a first stage -/

/-- The number of the term `k < M` of a merged first stage is the number `cE k` of the family
of the columns `l ≥ 1`. -/
theorem mergedCoef_of_lt {M k : ℕ} (h : k < M) (cE cO : ℕ → ℕ) :
    mergedCoef M cE cO k = cE k := by
  rw [mergedCoef, Nat.blt_eq.mpr h, Bool.cond_true]

/-- The number of the term `k ≥ M` of a merged first stage is the number `cO (k - M)` of the
family of column `0`. -/
theorem mergedCoef_of_le {M k : ℕ} (h : M ≤ k) (cE cO : ℕ → ℕ) :
    mergedCoef M cE cO k = cO (k - M) := by
  rw [mergedCoef, Bool.eq_false_iff.mpr (fun h' ↦ Nat.not_lt.mpr h (Nat.blt_eq.mp h')),
    Bool.cond_false, Nat.sub_eq]

/-- The family of the term `k` of a merged first stage of a stored odd field with `M` radial
modes: the family `κE` of the columns `l ≥ 1` for `k < M`, the family `κO` of column `0` at the
index `k - M` after that. -/
def mergedMode (M : ℕ) (κE κO : ℕ → ℝ → ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  if k < M then κE k β else κO (k - M) β

/-- **The merged family of two families with words and weights.** If `κE` and `κO` have the
numbers `cE`, `cO` at one bias `α` and the natural weights `WE`, `WO` on `M` rows (`ModesNear`),
then the merged family has the numbers `mergedCoef M cE cO` at the bias `α` and the weights
`mergedCoef M WE WO` on `2M` rows. For all pairs of families. -/
theorem modesNear_mergedMode {M : ℕ} {κE κO : ℕ → ℝ → ℝ} {β : ℝ} {cE cO : ℕ → ℕ} {α : ℕ}
    {WE WO : ℕ → ℕ} (hE : ModesNear M κE β cE α WE) (hO : ModesNear M κO β cO α WO) :
    ModesNear (2 * M) (mergedMode M κE κO) β (mergedCoef M cE cO) α (mergedCoef M WE WO) where
  near := fun k hk ↦ by
    by_cases h : k < M
    · rw [mergedMode, ite_eq_left h, mergedCoef_of_lt h, mergedCoef_of_lt h]
      exact hE.near k h
    · rw [mergedMode, ite_eq_right h, mergedCoef_of_le (Nat.not_lt.mp h),
        mergedCoef_of_le (Nat.not_lt.mp h)]
      exact hO.near (k - M) (by omega)
  size := fun k hk ↦ by
    by_cases h : k < M
    · rw [mergedMode, ite_eq_left h, mergedCoef_of_lt h]
      exact hE.size k h
    · rw [mergedMode, ite_eq_right h, mergedCoef_of_le (Nat.not_lt.mp h)]
      exact hO.size (k - M) (by omega)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
