/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.Total
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossNode
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.BlockData
public import CAS.Numerics.Tactic
import FloatLib.Tactic.Interval

/-!
# The enclosure of the cross matrix `X` of the odd family

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) is tested on the cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` of the fields `q_i = Q ψ̄_i / λ̄_i` of
the `25` retained odd eigenfunctions and the `25` stored odd inverse fields. The matrix test
asks that every entry is within `26 · 10⁻⁵` of a stored centre. Does the node family of
`ExactCert/OddCross/` give that?

## The idea

The five totals of the family hold, for every pair `(i, 25 + t)` of a block, the sum over the
`1280` nodes of the two slots of the pair with the integer weights of the rule. The slots of
the parts that multiply `π / 2` are `0`, so the value of a pair is a rational number, and the
diagonal values are at most `96`. The rule then gives `∫_Ω 2^-6 ⟨Q ψ̄_i, Φ_j⟩` within `9 · 10⁻⁸`
of that number: the rounding of the pairings is at most `4 · 10⁻¹²`, the error of the rows at
most `5 · 10⁻¹²`, and the remainder of the rule is at most `2π / (10⁷ · 2⁶)`, since the
constants of the rule are a theorem. Multiplying by `2⁶` and dividing by the eigenvalue, an
exact rational at least `0.478`, gives an entry of `X` within `2 · 10⁻⁵` of the rational
number `oddCrossQ i j`. The kernel compares these `625` rational numbers with the stored
centres, within `2 · 10⁻⁴`.

## Main results

All for one example, the November data.

* `oddCrossQ i j`: the rational entry read from the total of the block `j / 5`.
* `oddCrossTotal_piParts`, `oddCrossTotal_diagQ`, `oddCrossTotal_diagPhi`,
  `oddCrossTotal_center`: four kernel checks on the five totals.
* `ballRowError_november_le`, `oddCrossRho_le`: the error of the table rows is at most
  `10⁻¹²` and the error of the rows of a field at most `5 · 10⁻¹²`.
* `abs_crossQPhiRawOdd_sub_totalCrossQ_le`, `abs_crossQPhiRawOdd_sub_le` (all entries, no
  hypothesis): `|X_ij - oddCrossQ i j| ≤ 2 · 10⁻⁵`.
* `crossQPhi_enclosure` (all entries, no hypothesis): `|X_ij - centerX i j / 2³⁰| ≤ 26 · 10⁻⁵`.

## Relations

`oddCrossFlags`, `oddCrossAbs`, `oddCrossTotal`, `oddCrossTotalLit` (`Total.lean`),
`abs_integral_ball_oddCross_sub_le`, `crossQPhiRawOdd_eq`, `oddCrossRE`, `oddCrossRho`,
`oddCrossRho_eq`, `oddCrossRho_nonneg` (`Exact/OddFields/BallCrossNode.lean`),
`crossBlockRho_le_of_ballRowError_le` (`Exact/OddFields/BallBlockNode.lean`), `totalCrossQ`,
`abs_inv_mul_sub_totalCrossQ_le` (`Exact/Forcing/CrossRule.lean`),
`totalSlot_eq_tabPairSum_of_panels` (`Exact/Forcing/RuleTotals.lean`),
`tabGramValue_eq_signedSlot`, `tabGramError_le_of_bounds` (`Exact/Forcing/SectorQRule.lean`),
`qRowsError_le` (`Ball/QGram/QRowsError.lean`), `oddRowError_le`
(`Exact/Forcing/NovemberFieldRows.lean`), `oddEigenTable_eigenvalue_eq`,
`oddEigenTable_eigenvalue_ge` (`ExactCert/Forcing/OddValues.lean`), `centerX`
(`ExactCert/OddMatrix/BlockData.lean`) and `crossQPhiRawOdd` (`Exact/Candidates/OddGram.lean`).
The twin for the Gram matrix `GQ` is `ExactCert/OddQGram/Bound.lean`. `OddMatrix.thetaSBound`
(`ExactCert/OddMatrix/Enclosures.lean`) uses `crossQPhi_enclosure` in the matrix test of
`Θ_s^v`.

## What stays open

Nothing in these statements: they have no hypothesis, and with this enclosure `Θ_s^v ≤ 33.6`
is a theorem (`OddMatrix.thetaSBound`). The module imports the whole family, so it is built
only when the `400` node modules and the five totals are built. The four checks on the totals
call `cega [fast]`: kernel checks in the default profile of `lakefile.lean`, compiled code
with `-Kcertificates=fast`. The centres are floating-point values of a quadrature outside
Lean, rounded to the grid `2⁻³⁰`. They are not trusted: `oddCrossTotal_center` compares them
with the matrix that the kernel computes. The room of the four checks was not measured.
-/

@[expose] public noncomputable section

-- the declarations are elaborated one after the other, so that no two kernel checks run at once
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open Real CAS.Numerics MeasureTheory
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.OddMatrix
open NavierStokes.Nonuniqueness.Exact.OddFields NavierStokes.SpectralProfile.Eigenpair

/-! ### The kernel checks on the totals -/

/-- **The rational entry `(i, j)` of the cross matrix read from the totals**: the slot of the
pair `(i, 25 + j % 5)` of the total of the block `j / 5`, times `2⁶`, over the eigenvalue
`λ̄_i`. -/
def oddCrossQ (i j : Fin 25) : ℚ :=
  totalCrossQ 6 (oddK6Lam i) (oddCrossTotalLit ((j : ℕ) / 5)) 30 i (25 + (j : ℕ) % 5)

/-- The slots of the five totals that hold the parts multiplying `π / 2` are `0`: the three
rows of a table field have the kinds of the components of `Q ψ̄`, so no pairing has such a
part. -/
theorem oddCrossTotal_piParts :
    ∀ g : Fin 5, ∀ k < 465, signedSlot 256 (2 * k + 1) (oddCrossTotalLit g) = 0 := by
  cega [fast, batch := 5]

/-- The diagonal slots of the fields `Q ψ̄_a` in the five totals are at most `96 · 2 ^ 168`:
the integrals `∫_Ω |Q ψ̄_a|²` are at most `96`, up to the errors of the rule. -/
theorem oddCrossTotal_diagQ :
    ∀ g : Fin 5, ∀ a : Fin 25,
      signedSlot 256 (2 * pairIdx 30 a a) (oddCrossTotalLit g) ≤ 96 * 2 ^ 168 := by
  cega [fast, batch := 5]

/-- The diagonal slots of the five table fields of each total are at most `96 · 2 ^ 168`. By
the form of the node value such a slot stands for `2⁻¹² ∫_Ω |Φ_j|²`; no statement says so and
its size was not measured. One bound serves both kinds of diagonal slots in the error of an
entry. -/
theorem oddCrossTotal_diagPhi :
    ∀ g : Fin 5, ∀ s : Fin 5,
      signedSlot 256 (2 * pairIdx 30 (25 + (s : ℕ)) (25 + (s : ℕ))) (oddCrossTotalLit g) ≤
        96 * 2 ^ 168 := by
  cega [fast, batch := 5]

/-- **The rational entries read from the totals are within `2 · 10⁻⁴` of the stored centres**
of `X`, for all `625` entries: a comparison of rational numbers by the kernel. -/
theorem oddCrossTotal_center : ∀ i j : Fin 25,
    (centerX i j : ℚ) / 2 ^ 30 - 2 / 10 ^ 4 ≤ oddCrossQ i j ∧
      oddCrossQ i j ≤ (centerX i j : ℚ) / 2 ^ 30 + 2 / 10 ^ 4 := by
  cega [fast]

/-! ### The errors of the rows -/

/-- **The error of the table rows of a stored odd field of the November data is at most
`10⁻¹²`**: `ballRowError` for numerators that add up to at most `2¹¹⁵` on the grid `2⁻¹¹¹`,
`300` radial modes, the rounding `2⁵⁹`, the grid `2⁻⁶⁰` of the conversion and the scale `2⁻⁶`.
A comparison of rational numbers. -/
theorem ballRowError_november_le : ballRowError (2 ^ 115) 300 111 59 60 6 ≤ 1 / 10 ^ 12 := by
  unfold ballRowError ballStageWeight stageWeight
  norm_num

/-- **The pointwise error of the rows of a field of a block is at most `5 · 10⁻¹²`**: the
case of `crossBlockRho_le_of_ballRowError_le` at the error `10⁻¹²` of the table rows of the
stored odd fields (`ballRowError_november_le`). -/
theorem oddCrossRho_le : oddCrossRho ≤ 5 / 10 ^ 12 := by
  rw [oddCrossRho_eq]
  exact crossBlockRho_le_of_ballRowError_le ballRowError_november_le

/-! ### The entries -/

/-- **An entry of the cross matrix at the number read from the total of its block.** For a
block `g < 5`, an eigenfunction `i` and a stored field `b = 5 g + t`, the entry
`X_ib = ∫ ⟨q_i, Φ_b⟩` is within `2 · 10⁻⁵` of the rational number
`totalCrossQ 6 (oddK6Lam i) (oddCrossTotalLit g) 30 i (25 + t)`. The error of
`∫_Ω 2⁻⁶ ⟨Q ψ̄_i, Φ_b⟩` is at most `9 · 10⁻⁸`, and the eigenvalue is at least `0.478`. -/
theorem abs_crossQPhiRawOdd_sub_totalCrossQ_le {g : ℕ} (hg : g < 5) (i : Fin 25) (t : Fin 5)
    {b : Fin 25} (hb : (b : ℕ) = 5 * g + t) :
    |crossQPhiRawOdd i b -
        (totalCrossQ 6 (oddK6Lam i) (oddCrossTotalLit g) 30 i (25 + (t : ℕ)) : ℝ)| ≤
      2 / 10 ^ 5 := by
  have hi := i.isLt
  have ht := t.isLt
  -- the slots of the total of the block
  have hslot : ∀ k < 30 * (30 + 1),
      signedSlot 256 k (oddCrossTotalLit g) = tabPairSum (oddCrossOut g) k := fun k hk ↦
    totalSlot_eq_tabPairSum_of_panels (n := 930) (by norm_num) (oddCrossOut g)
      (oddCrossPanelSum g) (fun _ _ ↦ rfl) (oddCrossTotal g hg) (by omega)
  have hP : ∀ k, 2 * k + 1 < 30 * (30 + 1) →
      signedSlot 256 (2 * k + 1) (oddCrossTotalLit g) = 0 := fun k hk ↦
    oddCrossTotal_piParts ⟨g, hg⟩ k (by omega)
  -- the diagonal values
  have hVa : tabGramValue 30 (oddCrossOut g) i i ≤ 96 := by
    rw [tabGramValue_eq_signedSlot hslot hP (le_refl (i : ℕ)) (by omega),
      div_le_iff₀ (by positivity)]
    exact_mod_cast oddCrossTotal_diagQ ⟨g, hg⟩ i
  have hVb : tabGramValue 30 (oddCrossOut g) (25 + (t : ℕ)) (25 + (t : ℕ)) ≤ 96 := by
    rw [tabGramValue_eq_signedSlot hslot hP (le_refl (25 + (t : ℕ))) (by omega),
      div_le_iff₀ (by positivity)]
    exact_mod_cast oddCrossTotal_diagPhi ⟨g, hg⟩ t
  -- the error of the integral over the ball
  have herr : tabGramError oddCrossRE oddCrossRho (tabGramValue 30 (oddCrossOut g) i i)
      (tabGramValue 30 (oddCrossOut g) (25 + (t : ℕ)) (25 + (t : ℕ))) +
        2 * π * (1 / (10 ^ 7 * 2 ^ 6)) ≤ 9 / 10 ^ 8 := by
    have h1 := tabGramError_le_of_bounds (RE := oddCrossRE) (ρ := oddCrossRho)
      (RE' := 4 / 10 ^ 12) (ρ' := 5 / 10 ^ 12) (s := 10)
      (by unfold oddCrossRE tableRoundErr; interval) oddCrossRho_nonneg oddCrossRho_le hVa hVb
      (by norm_num) (by interval)
    have h2 : ((4 : ℝ) / 10 ^ 12 + 6 * (5 / 10 ^ 12) ^ 2) * (10923 + 1280 / 2 ^ 65) +
        525 * (5 / 10 ^ 12) * 10 + 1280 * 2 ^ 24 / 2 ^ 65 +
          2 * π * (1 / (10 ^ 7 * 2 ^ 6)) ≤ 9 / 10 ^ 8 := by interval
    linarith
  -- the scale and the eigenvalue
  have h := abs_inv_mul_sub_totalCrossQ_le (m := 30) (K := oddK6Lam i)
    (lam := oddEigenTable.eigenvalue i) (ℓ := 478 / 1000) (out := oddCrossOut g)
    (T := oddCrossTotalLit g) 6 (oddEigenTable_eigenvalue_eq i) (by norm_num)
    (oddEigenTable_eigenvalue_ge i) hslot hP (a := (i : ℕ)) (b := 25 + (t : ℕ)) (by omega)
    (by omega)
    ((abs_integral_ball_oddCross_sub_le (oddCrossFlags g hg) (oddCrossAbs g hg) i t hb).trans
      herr)
  rw [crossQPhiRawOdd_eq i b]
  exact h.trans (by interval)

/-- **Every entry of the cross matrix at the numbers read from the totals**:
`|X_ij - oddCrossQ i j| ≤ 2 · 10⁻⁵`. The stored field `j` is the field `j % 5` of the block
`j / 5`. -/
theorem abs_crossQPhiRawOdd_sub_le (i j : Fin 25) :
    |crossQPhiRawOdd i j - (oddCrossQ i j : ℝ)| ≤ 2 / 10 ^ 5 := by
  have hj := j.isLt
  unfold oddCrossQ
  exact abs_crossQPhiRawOdd_sub_totalCrossQ_le (g := (j : ℕ) / 5) (by omega) i
    ⟨(j : ℕ) % 5, Nat.mod_lt _ (by norm_num)⟩ (Nat.div_add_mod (j : ℕ) 5).symm

/-- **The enclosure of `X` at the stored centres**, for the November data: every entry of the
cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` of the fields `q_i = Q ψ̄_i / λ̄_i` of the `25` retained odd
eigenfunctions and the `25` stored odd inverse fields is within `26 · 10⁻⁵` of
`centerX i j / 2 ^ 30`. It is the hypothesis on `X` of the matrix test of `Θ_s^v`. The node
family proves it: the kernel of the forcing rows at the `1280` nodes of the radial rule for
five blocks of stored fields, summed, and compared with the centres. -/
theorem crossQPhi_enclosure :
    ∀ i j, |crossQPhiRawOdd i j - (centerX i j : ℝ) / 2 ^ 30| ≤ 26 / 10 ^ 5 := by
  intro i j
  have h1 := abs_crossQPhiRawOdd_sub_le i j
  obtain ⟨h2, h3⟩ := oddCrossTotal_center i j
  have h2' : (((centerX i j : ℚ) / 2 ^ 30 - 2 / 10 ^ 4 : ℚ) : ℝ) ≤ (oddCrossQ i j : ℝ) :=
    Rat.cast_le.mpr h2
  have h3' : (oddCrossQ i j : ℝ) ≤ (((centerX i j : ℚ) / 2 ^ 30 + 2 / 10 ^ 4 : ℚ) : ℝ) :=
    Rat.cast_le.mpr h3
  push_cast at h2' h3'
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

end NavierStokes.Nonuniqueness.Exact.November
