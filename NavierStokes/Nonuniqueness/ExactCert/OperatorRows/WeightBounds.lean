/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.TotalCheck
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorWeightSound
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowWeights
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MeshWords1410
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.NodeModes
public import NavierStokes.Nonuniqueness.ExactCert.Residual.WeightChecks

/-!
# The integer weights of the mesh `1410` enclose the three weights of the split rule

## Motivation

The total `opTotalAt` of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) uses
integer coefficients of the three forms, from the record `opWeights`. Do they bound the
coefficients `τ + τ² + M²`, `P + P² + M²` and `2M + 2τM + 2PM` at the weights `τ = splitTau`,
`P = splitPress 1`, `M = splitMix 1` of the mesh `1410`?

## The idea

Yes, by `WeightKernel.coef_mem`, once the three weights lie between the numerators of the
record. The first weight is `π d_i / 5640` and `π` lies between its first twenty decimals
(`splitTau_mem`). The third is the sine weight at the reversed node, which lies between the
stored bound less `2^40 + 5640` and the stored bound over `1410 · 2^100`
(`splitMix_one_mem_of_wordsSound` with the kernel check `Residual.tables_weight_check`); a
kernel check shows that every stored bound is above `2^40 + 5640`, so the natural subtraction
of the record is exact. The second is the first times `cos² β_i`, and the word of the cosine
is within one unit of `2^62 cos β_i` (`abs_cos_betaNode_sub_le`).

## Main results

One example (the mesh `1410` with the words and stored sine weights of the certificate of
(4.65)).

* `opWeights_dTau_pos`, `opWeights_dPress_pos`, `opWeights_dMix_pos`, `opWeights_mix_guard`:
  kernel checks.
* `opWeights_tau`, `opWeights_mix`, `opWeights_cos`, `opWeights_press`: the enclosures of the
  three weights and of the cosine at every row.
* `opWeights_coef_mem`: the bounds of the three coefficients at every row.

## Relations

`opWeights` (`TotalCheck.lean`), `WeightKernel.coef_mem`, `press_mem`
(`Exact/InverseResidual/OperatorWeightSound.lean`), `splitTau_mem`, `splitPress_one_eq`,
`splitMix_one_mem_of_wordsSound` (`OperatorRowWeights.lean`),
`Residual.wordsSound_trigTableLiteral1410` (`MeshWords1410.lean`). The result supplies the
hypotheses `haV0` to `haCh` of `integral_sq_fieldOperator_sub_le_sq_of_opTotal`.

## What stays open

Nothing for the weights. The bounds of the mesh rows (`hrow`) are proved for the November
record in `RowBound.lean` from `November.opRowsNear` (`EvenResidualBound.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (cosWord)
open NavierStokes.Nonuniqueness.Determinant (betaNode splitTau splitPress splitMix)

/-- The denominator of the first weight is positive: a kernel check. -/
theorem opWeights_dTau_pos : 0 < opWeights.dTau := by cega

/-- The denominator of the second weight is positive: a kernel check. -/
theorem opWeights_dPress_pos : 0 < opWeights.dPress := by cega

/-- The denominator of the third weight is positive: a kernel check. -/
theorem opWeights_dMix_pos : 0 < opWeights.dMix := by cega

/-- Every stored sine weight of the mesh `1410` is at least `2^40 + 5640`: a kernel check. -/
theorem opWeights_mix_guard :
    natAll 1411 (fun n ↦ Nat.ble (Nat.add (Nat.pow 2 40) 5640) (Residual.weightRow n)) =
      true := by
  cega

/-- **The first weight between its numerators**, at every row of the mesh `1410`. -/
theorem opWeights_tau (i : Fin 1411) :
    (opWeights.tauL i : ℝ) / opWeights.dTau ≤ splitTau 1410 i ∧
      splitTau 1410 i ≤ (opWeights.tauH i : ℝ) / opWeights.dTau := by
  have h := splitTau_mem 1410 i
  have h2 : opWeights.dTau = 10 ^ 20 * (4 * 1410) := rfl
  have hL : (opWeights.tauL i : ℝ) / opWeights.dTau =
      3.14159265358979323846 * (trapezoidDouble 1410 i : ℝ) / (4 * ((1410 : ℕ) : ℝ)) := by
    have h1 : opWeights.tauL i = 314159265358979323846 * trapezoidDouble 1410 i := rfl
    rw [h1, h2]
    push_cast
    generalize (trapezoidDouble 1410 i : ℝ) = d
    norm_num
    ring
  have hH : (opWeights.tauH i : ℝ) / opWeights.dTau =
      3.14159265358979323847 * (trapezoidDouble 1410 i : ℝ) / (4 * ((1410 : ℕ) : ℝ)) := by
    have h1 : opWeights.tauH i = 314159265358979323847 * trapezoidDouble 1410 i := rfl
    rw [h1, h2]
    push_cast
    generalize (trapezoidDouble 1410 i : ℝ) = d
    norm_num
    ring
  rw [hL, hH]
  exact h

/-- **The third weight between its numerators**, at every row of the mesh `1410`. -/
theorem opWeights_mix (i : Fin 1411) :
    (opWeights.mixL i : ℝ) / opWeights.dMix ≤ splitMix 1 1410 i ∧
      splitMix 1 1410 i ≤ (opWeights.mixH i : ℝ) / opWeights.dMix := by
  have h := splitMix_one_mem_of_wordsSound (Nn := 1410) (by norm_num)
    Residual.wordsSound_trigTableLiteral1410 (q := 100) (by norm_num) i
  have hi : (i : ℕ) < 1411 := i.isLt
  have hW : Residual.weightRow (1410 - i) =
      sinWeightUpper 1410 100 (cosWord 1410 Residual.trigTableLiteral1410) (1410 - i) :=
    Residual.tables_weight_check ⟨1410 - i, by omega⟩
  have hg : 2 ^ 40 + 5640 ≤ Residual.weightRow (1410 - i) :=
    Nat.le_of_ble_eq_true (natAll_spec opWeights_mix_guard (by omega : 1410 - (i : ℕ) < 1411))
  have hD : (opWeights.dMix : ℝ) = ((1410 : ℕ) : ℝ) * 2 ^ 100 := by
    have e : opWeights.dMix = 1410 * 2 ^ 100 := rfl
    rw [e, Nat.cast_mul, Nat.cast_pow]
    norm_num
  have hH : (opWeights.mixH i : ℝ) =
      (sinWeightUpper 1410 100 (cosWord 1410 Residual.trigTableLiteral1410) (1410 - i) : ℝ) := by
    have e : opWeights.mixH i = Residual.weightRow (1410 - i) := rfl
    rw [e, hW]
  have hL : (opWeights.mixL i : ℝ) =
      (sinWeightUpper 1410 100 (cosWord 1410 Residual.trigTableLiteral1410) (1410 - i) : ℝ) -
        (2 ^ (100 - 60) + 4 * ((1410 : ℕ) : ℝ)) := by
    have e : opWeights.mixL i = Residual.weightRow (1410 - i) - (2 ^ 40 + 5640) := rfl
    rw [e, Nat.cast_sub hg, hW]
    push_cast
    norm_num
  rw [hL, hH, hD]
  exact h

/-- **The cosine of a node between its numerators**, at every row of the mesh `1410`: the word
of the cosine, without its offset, is within one unit of `2^62 cos β_i`, and `cos β_i ≥ 0`. -/
theorem opWeights_cos (i : Fin 1411) :
    (opWeights.cosL i : ℝ) / 2 ^ 62 ≤ Real.cos (betaNode 1410 i) ∧
      Real.cos (betaNode 1410 i) ≤ (opWeights.cosH i : ℝ) / 2 ^ 62 := by
  have h := abs_cos_betaNode_sub_le (N := 1410) (by norm_num)
    Residual.wordsSound_trigTableLiteral1410 (i : ℕ)
  have hi : (i : ℕ) ≤ 1410 := Nat.lt_succ_iff.mp i.isLt
  have hi' : ((i : ℕ) : ℝ) ≤ 1410 := by exact_mod_cast hi
  have hc0 : 0 ≤ Real.cos (betaNode 1410 i) := by
    have hπ := Real.pi_pos
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have h0 : (0 : ℝ) ≤ betaNode 1410 i := by
        unfold betaNode
        positivity
      linarith
    · unfold betaNode
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] at h
  exact opWeights.cos_mem i hc0 h

/-- **The second weight between its numerators**, at every row of the mesh `1410`. -/
theorem opWeights_press (i : Fin 1411) :
    (opWeights.pressL i : ℝ) / opWeights.dPress ≤ splitPress 1 1410 i ∧
      splitPress 1 1410 i ≤ (opWeights.pressH i : ℝ) / opWeights.dPress := by
  have e : splitPress 1 1410 i = splitTau 1410 i * Real.cos (betaNode 1410 i) ^ 2 := by
    rw [splitPress_one_eq, splitTau_eq]
  rw [e]
  exact opWeights.press_mem opWeights_dTau_pos i (opWeights_tau i) (opWeights_cos i)

/-- **The integer coefficients of the total bound the coefficients of the three forms**, at
every row of the mesh `1410`, for the parameter `1` of the polarized bound. -/
theorem opWeights_coef_mem (i : Fin 1411) :
    (0 ≤ splitTau 1410 i + 1 * (splitTau 1410 i ^ 2 + splitMix 1 1410 i ^ 2) ∧
        splitTau 1410 i + 1 * (splitTau 1410 i ^ 2 + splitMix 1 1410 i ^ 2) ≤
          (opWeights.coefV i : ℝ) / opWeights.dV) ∧
      (0 ≤ splitPress 1 1410 i + 1 * (splitPress 1 1410 i ^ 2 + splitMix 1 1410 i ^ 2) ∧
        splitPress 1 1410 i + 1 * (splitPress 1 1410 i ^ 2 + splitMix 1 1410 i ^ 2) ≤
          (opWeights.coefG i : ℝ) / opWeights.dG) ∧
      (0 ≤ 2 * splitMix 1 1410 i + 1 * (2 * splitTau 1410 i * splitMix 1 1410 i +
          2 * splitPress 1 1410 i * splitMix 1 1410 i) ∧
        (opWeights.coefCL i : ℝ) / opWeights.dC ≤
          2 * splitMix 1 1410 i + 1 * (2 * splitTau 1410 i * splitMix 1 1410 i +
            2 * splitPress 1 1410 i * splitMix 1 1410 i) ∧
        2 * splitMix 1 1410 i + 1 * (2 * splitTau 1410 i * splitMix 1 1410 i +
            2 * splitPress 1 1410 i * splitMix 1 1410 i) ≤
          (opWeights.coefCH i : ℝ) / opWeights.dC) :=
  opWeights.coef_mem opWeights_dTau_pos opWeights_dPress_pos opWeights_dMix_pos i
    (opWeights_tau i) (opWeights_press i) (opWeights_mix i)

end NavierStokes.Nonuniqueness.Exact.November
