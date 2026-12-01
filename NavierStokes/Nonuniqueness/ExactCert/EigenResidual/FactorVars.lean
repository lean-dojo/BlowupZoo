/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FactorErrors
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FactorRows

/-!
# The 29 program variables of the stored odd field against the tables of the data rows

## Motivation

The variables `14` to `39` and `50` to `52` of the row program are slots of the 29 factor rows of
the stored odd field. How far is such a variable from a number that is close to the value, at the
exact angles, of the table of the data rows?

## The idea

Each variable is slot `n` of its factor row over `2^244` (`scaledVars_eigenProgramVars_later`,
`scaledVars_eigenProgramVars_pressure`). The row is within `T.rowErr` of the table with the stored
modes (`OddTables.Sound.abs_approxEval_sub_eigenRow_0` to `_28`), and the stored modes are within
`2^-62` of the cosines and sines. So `abs_sub_row_le_of_table` gives: if `E` is within `νΔ` of the
value of the table at `(β_j, θ_n)`, `ν` bounds the `ℓ¹` norm of the table and `τ` bounds `T.rowErr`,
the variable is within `ν (2 · 2^-62 + 2^-124) + νΔ + τ` of `E`, and its absolute value is at most
`ν + νΔ` plus this error.

## Main results

All for sound tables `O : OddTables L` and `T : ThetaTables Lp P` with `L ≤ Lp` and
`O.Fits T Kc Kq`, every mesh `N` whose literal holds `trigTable N 62`, every `M` with
`(M + 1) (2M + 3)^2 2^63 < 2^98`, packed data rows, every row `j`, every node `n ≤ P` and all
numbers `E`, `ν`, `νΔ`, `τ` (scope: all); the factors with a quotient in `β` for `M < 2^14`.

* `OddTables.Sound.abs_sub_eigenProgramVars_0` to `_28`: the 29 statements, for the variables `14`
  to `39` and `50` to `52`.

## Relations

This is the part of `ThetaTables.Sound.abs_exactNodeVars_sub_chainNodeVars_le`
(`ExactCert/Residual/Chain.lean`) after the passage from the candidate to the data rows, for one
factor at a time. With `E` the exact variable `eigenExactVars`, the statements give the hypotheses
`hX` and `he` of the two theorems of `EigenResidual.Assembly` for these 29 variables.

## What stays open

The hypothesis `hE` is not proved here: that `eigenExactVars` at the index of a factor is within
`νΔ` of the value of the table of the data rows. `EigenResidual.ExactTables` proves it from rational
arrays of the stored odd field, and `EigenResidual.FactorChain` puts the two together.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig CAS.Analysis
open NavierStokes.Nonuniqueness.Exact.Residual

variable {Lp L P : ℕ} {T : ThetaTables Lp P} {O : OddTables L}

/-- The program variable `14` (`V0`, the factor row `0` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_0 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (Eigenpair.SineTrig.radialTable (dataArray L M radRow))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.radialTable (dataArray L M radRow))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 14| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 14| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 14 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 0) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 0) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_0 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad j hn).trans hτ)

/-- The program variable `15` (`V0b`, the factor row `1` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_1 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dβ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dβ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 15| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 15| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 15 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 1) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 1) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_1 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad j hn).trans hτ)

/-- The program variable `16` (`V0bb`, the factor row `2` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_2 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dβ).dβ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dβ).dβ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 16| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 16| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 16 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 2) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 2) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_2 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad j hn).trans hτ)

/-- The program variable `17` (`V0t`, the factor row `3` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_3 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 17| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 17| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 17 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 3) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 3) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_3 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad j hn).trans hτ)

/-- The program variable `18` (`Q0`, the factor row `4` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_4 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow)))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow)))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 18| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 18| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 18 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 4) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 4) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_4 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad j hn).trans hτ)

/-- The program variable `19` (`Q0t`, the factor row `5` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_5 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 19| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 19| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 19 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 5) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 5) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_5 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad j hn).trans hτ)

/-- The program variable `20` (`Z`, the factor row `6` of the stored odd field) against a number `E`
within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size, for
sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_6 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 20| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 20| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 20 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 6) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 6) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_6 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad j hn).trans hτ)

/-- The program variable `21` (`Zt`, the factor row `7` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_7 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ)).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ)).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 21| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 21| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 21 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 7) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 7) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_7 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad j hn).trans hτ)

/-- The program variable `22` (`V1`, the factor row `8` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_8 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 22| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 22| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 22 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 8) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 8) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_8 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol j hn).trans hτ)

/-- The program variable `23` (`V1b`, the factor row `9` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_9 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dβ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dβ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 23| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 23| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 23 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 9) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 9) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_9 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol j hn).trans hτ)

/-- The program variable `24` (`V1bb`, the factor row `10` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_10 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dβ).dβ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dβ).dβ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 24| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 24| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 24 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 10) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 10) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_10 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol j hn).trans hτ)

/-- The program variable `25` (`V1t`, the factor row `11` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_11 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 25| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 25| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 25 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 11) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 11) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_11 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol j hn).trans hτ)

/-- The program variable `26` (`W1`, the factor row `12` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_12 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow))))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow))))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 26| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 26| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 26 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 12) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 12) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_12 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol j hn).trans hτ)

/-- The program variable `27` (`W1t`, the factor row `13` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_13 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 27| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 27| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 27 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 13) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 13) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_13 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol j hn).trans hτ)

/-- The program variable `28` (`W1tt`, the factor row `14` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_14 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))).dθ).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))).dθ).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 28| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 28| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 28 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 14) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 14) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_14 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol j hn).trans hτ)

/-- The program variable `29` (`V2`, the factor row `15` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_15 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (Eigenpair.SineTrig.swirlTable (dataArray L M swRow))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.swirlTable (dataArray L M swRow))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 29| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 29| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 29 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 15) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 15) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_15 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw j hn).trans hτ)

/-- The program variable `30` (`V2b`, the factor row `16` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_16 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dβ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dβ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 30| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 30| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 30 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 16) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 16) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_16 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw j hn).trans hτ)

/-- The program variable `31` (`V2bb`, the factor row `17` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_17 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dβ).dβ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dβ).dβ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 31| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 31| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 31 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 17) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 17) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_17 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw j hn).trans hτ)

/-- The program variable `32` (`V2t`, the factor row `18` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_18 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 32| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 32| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 32 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 18) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 18) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_18 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw j hn).trans hτ)

/-- The program variable `33` (`V2q`, the factor row `19` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_19 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (divSinθ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (divSinθ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 33| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 33| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 33 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 19) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 19) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_19 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw j hn).trans hτ)

/-- The program variable `34` (`W2`, the factor row `20` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_20 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow))))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow))))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 34| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 34| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 34 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 20) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 20) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_20 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw j hn).trans hτ)

/-- The program variable `35` (`W2t`, the factor row `21` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_21 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 35| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 35| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 35 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 21) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 21) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_21 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw j hn).trans hτ)

/-- The program variable `36` (`W2tt`, the factor row `22` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_22 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))).dθ).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))).dθ).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 36| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 36| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 36 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 22) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 22) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_22 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw j hn).trans hτ)

/-- The program variable `37` (`D0`, the factor row `23` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_23 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow)))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow)))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 37| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 37| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 37 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 23) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 23) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_23 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad j hn).trans hτ)

/-- The program variable `38` (`D1`, the factor row `24` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_24 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 38| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 38| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 38 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 24) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 24) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_24 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol j hn).trans hτ)

/-- The program variable `39` (`D2`, the factor row `25` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_25 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 39| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 39| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 39 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 25) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_later T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (t := 25) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_25 hT hL hF hM hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw j hn).trans hτ)

/-- The program variable `50` (`P`, the factor row `26` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_26 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        (FiniteRank.OddTrig.pressureTable (dataArray L M prRow))
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        (FiniteRank.OddTrig.pressureTable (dataArray L M prRow))
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 50| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 50| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 50 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 26) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_pressure T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (s := 0) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_26 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpr j hn).trans hτ)

/-- The program variable `51` (`Pb`, the factor row `27` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_27 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable (dataArray L M prRow)).dβ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable (dataArray L M prRow)).dβ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 51| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 51| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 51 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 27) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_pressure T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (s := 1) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_27 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpr j hn).trans hτ)

/-- The program variable `52` (`Pt`, the factor row `28` of the stored odd field) against a number
`E` within `νΔ` of the value of its table of the data rows at `(β_j, θ_n)`: the error and the size,
for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_sub_eigenProgramVars_28 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) {E ν νΔ : ℝ}
    (hE : |E - TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable (dataArray L M prRow)).dθ)
        ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P))| ≤ νΔ)
    (hν : TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable (dataArray L M prRow)).dθ)
        ≤ ν) :
    |E - scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 52| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 52| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have key : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 52 =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 28) : ℝ) /
        2 ^ 244 :=
    scaledVars_eigenProgramVars_pressure T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n (s := 2) (by norm_num)
  rw [key]
  exact abs_sub_row_le_of_table _ _ _ _ _ (abs_betaModesOf_sub_le hN hlit hwords j)
    (hT.abs_modes_sub_le n) hE hν
    ((hO.abs_approxEval_sub_eigenRow_28 hT hL hF hRb (radRow := radRow)
      (polRow := polRow) (swRow := swRow) (prRow := prRow) hpr j hn).trans hτ)

end NavierStokes.Nonuniqueness.Exact.EigenResidual
