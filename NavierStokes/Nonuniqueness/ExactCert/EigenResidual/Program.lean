/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.BetaCoefficients
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowCheck
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Program
public import CAS.Numerics.FactorRowError

/-!
# The row program of the eigenpair residual

## Motivation

At the row `β_j` the check of the eigenpair residual needs 53 node variables at every `θ`
node: ten factors of the profile, 26 of the columns `l ≥ 1` and of the swirl of the stored
eigenfunction, three of its pressure, and ten numbers of its column 0. Which packed numbers are
they, and how far is each slot from a sum that no longer has a floor in it?

## The idea

The ten factors of the profile are the rows `0, 1, 3, 8, 9, 11, 15, 16, 18, 19` of
`ThetaTables.programRow`, at the nodes of the new mesh in `β`; nothing is changed in them. The
29 factor rows of the stored odd field are three-stage sums `CAS.Numerics.factorRow` with the
parameters `eigenSpec`: the `β` coefficients of `EigenResidual.BetaCoefficients`, the data rows
of the later columns (the radial and polar rows with column 0 set to zero), of the swirl and of
the pressure, the conversion rows `OddTables` of the odd Legendre layout, and the node rows of
the tables of (4.65), which hold every frequency that is needed. Column 0 has one angular mode,
so its ten numbers are first stages on rows of one slot (`firstScalar`).

The error of a factor row against the separable triple sum of its ingredients
(`FactorSpec.approx`) is the error of the floor in the second stage. It is
`CAS.Numerics.abs_sub_factorRow_le`, stated once for every specification
(`FactorSpec.abs_approx_sub_factorRow_le`).

## Main results

All for every size of the tables, every mesh and every data (scope: all).

* `OddTables`: the conversion rows of the odd layout.
* `eigenSpec`, `eigenRow`: the 29 factor rows of the stored odd field.
* `firstScalar`: the ten numbers of column 0.
* `profileFactor`, `eigenProgramVars`: the 53 node variables of a row.
* `FactorSpec.approx`, `FactorSpec.abs_approx_sub_factorRow_le`: the error of a factor row.

## Relations

`ThetaTables`, `ThetaTables.programRow` and `thirdStageSum_le` are those of the (4.65)
certificate, used as they are. `FactorSpec` is level 8's. This module is the twin of
`ThetaTables.programSpec` for the stored odd layout: the families are those of
`FAMILY_ODD` in `generate-eigen-residual.py`, whose mirror computes the same rows.
`EigenResidual.RowCheck` consumes `eigenProgramVars`.

## What stays open

* `eigenRow` forms every stage of every factor anew. The profile's `programRow` shares first
  and second stages between factors by naming them (here there would be 9 first and 13 second
  stages for the 29 factors). Naming them has little to gain: formed in one declaration, the 29
  rows of the row 929 take 3.3 s in the kernel, against 9.9 s in all when each is formed in a
  declaration of its own (scratch modules, 2026-11-27), so the kernel shares work between the
  factors of a row. A change of `eigenRow` would change every row check of the family.
* That `FactorSpec.approx` of a factor is the value of its table with the stored modes (the
  twins of `ThetaTables.Sound.form_*` and of `approxEval_*`), and the facts about `OddTables`
  that this needs, are not here: they are in `EigenResidual.OddForms`, `FactorModes` and
  `OddSound`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics Finset NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Residual

/-- The conversion rows of the odd angular layout with `L` modes. Rows are packed. Nothing is
assumed here. -/
structure OddTables (L : ℕ) where
  /-- The width of a slot of a conversion row. -/
  wc : ℕ
  /-- The width of a slot of a quotient row. -/
  wq : ℕ
  /-- Row `l < L` of the numerators over `2^(4L)` of `P_{2l+1}(cos θ)` in `cos ((2j+1)θ)`:
  `L` slots of width `wc`. -/
  conv : ℕ → ℕ
  /-- Row `l < L` of the numerators over `2^(4L)` of `-∂_θ P_{2l+1}(cos θ) / sin θ` in
  `cos (2sθ)`: `L` slots of width `wq`. -/
  quot : ℕ → ℕ
  /-- Row `l < L` of the weights of `cos ((2t+1)θ)` in `sin ((2l+2)θ) / sin θ`, which are `2`
  for `t ≤ l`: `L` slots of 240 bits. -/
  swirl : ℕ → ℕ
  /-- Row `l < L` of the identity: `L` slots of 240 bits. -/
  ident : ℕ → ℕ

variable {Lp L P : ℕ}

/-- The parameters of the factor row `t < 29` of the stored odd field at the `β` row `j`: the
rows `0` to `25` are the factors of the later columns and of the swirl (the node variables `14`
to `39`), the rows `26` to `28` those of the pressure (`50` to `52`). The node rows are those
of the tables `T` of the profile. -/
def eigenSpec (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : FactorSpec :=
  match t with
  | 0 => ⟨M, betaCoefSinE N M lit j, radRow, O.wc, L, O.conv, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 1 => ⟨M, betaCoefDCosE N M lit j, radRow, O.wc, L, O.conv, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 2 => ⟨M, betaCoefDDSinE N M lit j, radRow, O.wc, L, O.conv, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 3 => ⟨M, betaCoefSinE N M lit j, radRow, O.wc, L, O.conv, 4 * L,
      fun _ ↦ 0, fun k ↦ 2 * k + 1, fun k ↦ T.sin (2 * k + 1)⟩
  | 4 => ⟨M, betaCoefQE N M lit j, radRow, O.wc, L, O.conv, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 5 => ⟨M, betaCoefQE N M lit j, radRow, O.wc, L, O.conv, 4 * L,
      fun _ ↦ 0, fun k ↦ 2 * k + 1, fun k ↦ T.sin (2 * k + 1)⟩
  | 6 => ⟨M, betaCoefQE N M lit j, radRow, O.wq, L, O.quot, 4 * L,
      fun _ ↦ 0, fun _ ↦ 1, fun k ↦ T.cos (2 * k)⟩
  | 7 => ⟨M, betaCoefQE N M lit j, radRow, O.wq, L, O.quot, 4 * L,
      fun k ↦ 2 * k, fun _ ↦ 0, fun k ↦ T.sin (2 * k)⟩
  | 8 => ⟨M + 1, betaCoefSinE N M lit j, polRow, O.wc, L, O.conv, 4 * L,
      fun k ↦ 2 * k + 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 1)⟩
  | 9 => ⟨M + 1, betaCoefDCosE N M lit j, polRow, O.wc, L, O.conv, 4 * L,
      fun k ↦ 2 * k + 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 1)⟩
  | 10 => ⟨M + 1, betaCoefDDSinE N M lit j, polRow, O.wc, L, O.conv, 4 * L,
      fun k ↦ 2 * k + 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 1)⟩
  | 11 => ⟨M + 1, betaCoefSinE N M lit j, polRow, O.wc, L, O.conv, 4 * L,
      fun k ↦ (2 * k + 1) ^ 2, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 12 => ⟨M + 1, betaCoefQE N M lit j, polRow, O.wq, L, O.quot, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 13 => ⟨M + 1, betaCoefQE N M lit j, polRow, O.wq, L, O.quot, 4 * L,
      fun _ ↦ 0, fun k ↦ 2 * k, fun k ↦ T.sin (2 * k)⟩
  | 14 => ⟨M + 1, betaCoefQE N M lit j, polRow, O.wq, L, O.quot, 4 * L,
      fun _ ↦ 0, fun k ↦ 4 * k ^ 2, fun k ↦ T.cos (2 * k)⟩
  | 15 => ⟨M, betaCoefSinE N M lit j, swRow, 240, L, O.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 2)⟩
  | 16 => ⟨M, betaCoefDCosE N M lit j, swRow, 240, L, O.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 2)⟩
  | 17 => ⟨M, betaCoefDDSinE N M lit j, swRow, 240, L, O.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 2)⟩
  | 18 => ⟨M, betaCoefSinE N M lit j, swRow, 240, L, O.ident, 0,
      fun k ↦ 2 * k + 2, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 2)⟩
  | 19 => ⟨M, betaCoefSinE N M lit j, swRow, 240, L, O.swirl, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 20 => ⟨M, betaCoefQE N M lit j, swRow, 240, L, O.swirl, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 21 => ⟨M, betaCoefQE N M lit j, swRow, 240, L, O.swirl, 0,
      fun _ ↦ 0, fun k ↦ 2 * k + 1, fun k ↦ T.sin (2 * k + 1)⟩
  | 22 => ⟨M, betaCoefQE N M lit j, swRow, 240, L, O.swirl, 0,
      fun _ ↦ 0, fun k ↦ (2 * k + 1) ^ 2, fun k ↦ T.cos (2 * k + 1)⟩
  | 23 => ⟨M, betaCoefDE N M lit j, radRow, O.wc, L, O.conv, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 24 => ⟨M + 1, betaCoefDE N M lit j, polRow, O.wc, L, O.conv, 4 * L,
      fun k ↦ 2 * k + 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 1)⟩
  | 25 => ⟨M, betaCoefDE N M lit j, swRow, 240, L, O.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 2)⟩
  | 26 => ⟨M, betaCoefSinE N M lit j, prRow, 240, L, O.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 27 => ⟨M, betaCoefDCosE N M lit j, prRow, 240, L, O.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 28 => ⟨M, betaCoefSinE N M lit j, prRow, 240, L, O.ident, 0,
      fun _ ↦ 0, fun k ↦ 2 * k + 1, fun k ↦ T.sin (2 * k + 1)⟩
  | _ => ⟨0, fun _ ↦ 0, fun _ ↦ 0, 0, 0, fun _ ↦ 0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The packed values at the `P + 1` nodes in `θ` of the factor row `t` of the stored odd field
at the `β` row `j`: `factorRow` on the parameters `eigenSpec`. -/
def eigenRow (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  let s := eigenSpec T O N M lit radRow polRow swRow prRow j t
  factorRow 224 L s.rows (betaBiasE M) s.coef s.data s.width s.count s.conv s.shift 352 (P + 1)
    T.bias s.cp s.cn s.node

/-- The number `i < 10` of column 0 at the `β` row `j`, biased by `slotBias 224`: a first stage
on the rows of one slot `a0Row` (the radial column 0, `M` rows) or `b0Row` (the polar column 0,
`M + 1` rows). In the order of the node variables `40` to `49`: `f`, `f'`, `f''`, `g`, `g'`,
`g''`, the two quotients by `sin β`, the two quotients by `cos β`. -/
def firstScalar (N M lit : ℕ) (a0Row b0Row : ℕ → ℕ) (j i : ℕ) : ℕ :=
  match i with
  | 0 => packedRowCombination 224 1 M (betaBiasE M) (betaCoefCosO N M lit j) a0Row
  | 1 => packedRowCombination 224 1 M (betaBiasE M) (betaCoefDSinNegO N M lit j) a0Row
  | 2 => packedRowCombination 224 1 M (betaBiasE M) (betaCoefDDCosNegO N M lit j) a0Row
  | 3 => packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefCosO N M lit j) b0Row
  | 4 => packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefDSinNegO N M lit j) b0Row
  | 5 => packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefDDCosNegO N M lit j) b0Row
  | 6 => packedRowCombination 224 1 M (betaBiasE M) (betaCoefQO N M lit j) a0Row
  | 7 => packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefQO N M lit j) b0Row
  | 8 => packedRowCombination 224 1 M (betaBiasE M) (betaCoefDCO N M lit j) a0Row
  | 9 => packedRowCombination 224 1 (M + 1) (betaBiasE M) (betaCoefDCO N M lit j) b0Row
  | _ => 0

/-- The index among the 26 factors of (4.65) of the profile factor `t < 10` of the linearized
formula: values, `β` derivatives and `θ` derivatives of the three components, and the swirl
divided by `sin θ`. -/
def profileFactor (t : ℕ) : ℕ :=
  match t with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 8 | 4 => 9 | 5 => 11 | 6 => 15 | 7 => 16 | 8 => 18
  | _ => 19

/-- The 53 node variables of the row `j` at the `θ` node `n`: the words of the angles from the
literal `lit` of the mesh `N` in `β` and from the literal of `T` in `θ`, the ten factor rows of
the profile with `Mp` modes and its data rows, the 29 factor rows of the stored odd field with
`M` modes, and the ten numbers of its column 0. -/
def eigenProgramVars (T : ThetaTables Lp P) (O : OddTables L) (N Mp M lit : ℕ)
    (pRad pPol pSw pPr radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ) (j : ℕ) :
    ℕ → ℕ → ℕ × ℕ :=
  eigenNodeVars (betaWord N lit 1 1 j) (betaWord N lit 0 1 j) (betaWord P T.lit 1 1)
    (betaWord P T.lit 0 1)
    (fun t ↦ cond (Nat.blt t 10) (T.programRow N Mp lit pRad pPol pSw pPr j (profileFactor t))
      (eigenRow T O N M lit radRow polRow swRow prRow j (t - 10)))
    (firstScalar N M lit a0Row b0Row j)

/-- The separable triple sum that the factor row of the parameters `s` approximates at the `θ`
node `n`: the data slots over `2^120`, the `β` coefficients without the bias `α` over `2^62`,
the conversion slots over `2^shift`, the integer factors and the node slots over `2^62`. -/
noncomputable def _root_.NavierStokes.SpectralProfile.FactorSpec.approx (s : FactorSpec)
    (L α n : ℕ) : ℝ :=
  ∑ m ∈ range s.rows, ∑ l ∈ range L,
    (signedSlot 224 l (s.data m) : ℝ) / 2 ^ 120 * ((((s.coef m : ℤ) - α : ℤ) : ℝ) / 2 ^ 62) *
      ∑ k ∈ range s.count, (signedSlot s.width k (s.conv l) : ℝ) / 2 ^ s.shift *
        (((s.cp k : ℤ) - s.cn k : ℤ) : ℝ) * ((signedSlot 352 n (s.node k) : ℝ) / 2 ^ 62)

/-- **The error of a factor row against its triple sum**, for every specification. If the data
rows, the conversion rows and the node rows fit their slots, the data slots, the coefficients
without the bias, the conversion slots and the integer factors are at most `Db`, `Rb`, `Kb` and
`cb` in absolute value, the node slots at most `2^63`, and the three stages fit, then slot
`n ≤ P` of the factor row over `2^244` is within `count · cb · 2^63 / 2^244` of the triple
sum. This is `CAS.Numerics.abs_sub_factorRow_le` with the bound of the third stage. -/
theorem _root_.NavierStokes.SpectralProfile.FactorSpec.abs_approx_sub_factorRow_le
    (s : FactorSpec) {L P α α₃ Db Rb Kb cb : ℕ} {n : ℕ} (hn : n < P + 1)
    (hDrow : ∀ m < s.rows, s.data m < 2 ^ (224 * L))
    (hKrow : ∀ l < L, s.conv l < 2 ^ (s.width * s.count))
    (hGrow : ∀ k < s.count, s.node k < 2 ^ (352 * (P + 1)))
    (hD : ∀ m < s.rows, ∀ l < L, (signedSlot 224 l (s.data m)).natAbs ≤ Db)
    (hR : ∀ m < s.rows, ((s.coef m : ℤ) - α).natAbs ≤ Rb)
    (hK : ∀ l < L, ∀ k < s.count, (signedSlot s.width k (s.conv l)).natAbs ≤ Kb)
    (hc : ∀ k < s.count, ((s.cp k : ℤ) - s.cn k).natAbs ≤ cb)
    (hG : ∀ n < P + 1, ∀ k < s.count, (signedSlot 352 n (s.node k)).natAbs ≤ 2 ^ 63)
    (he : s.shift < s.width) (h₁ : 2 * s.rows * Rb * Db < 2 ^ 224)
    (h₂ : 2 * L * (s.rows * Rb * Db) * Kb < 2 ^ s.width)
    (h₃ : 2 * s.count * (cb * 2 ^ (s.width - 1 - s.shift)) * 2 ^ 63 < 2 ^ 352)
    (hα : cb * 2 ^ (s.width - 1 - s.shift) ≤ α₃) :
    |s.approx L α n - (signedSlot 352 n (factorRow 224 L s.rows α s.coef s.data s.width
        s.count s.conv s.shift 352 (P + 1) α₃ s.cp s.cn s.node) : ℝ) / 2 ^ 244| ≤
      (s.count : ℝ) * ((cb : ℝ) * 2 ^ 63) / 2 ^ 244 :=
  (abs_sub_factorRow_le (s₁ := 120) (s₂ := 62) (s₃ := 62) (s.approx L α n) hn rfl hDrow hKrow
    hGrow hD hR hK hc hG he h₁ h₂ h₃ hα).trans
    (thirdStageSum_le le_rfl hc fun k hk ↦ hG n hn k hk)

end NavierStokes.Nonuniqueness.Exact.EigenResidual
