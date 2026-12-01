/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FactorChain
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TableNorms

/-!
# The 29 variables of the stored odd field in one statement

## Motivation

`EigenResidual.FactorChain` bounds the error and the size of each of the 29 program variables of the
stored odd field in a statement of its own. The theorems that use them quantify over the variable.
What is the one statement over the index of the factor?

## The idea

Nothing new is proved. The norms of the 29 tables are the values of `eigenTableNorm` at the index of
the factor, so two functions `ν` and `νΔ` that bound `eigenTableNorm` of the data rows and of the
differences of the arrays give the hypotheses of every statement of `FactorChain`, and a case
distinction over the index gives the statement.

## Main results

For sound tables that fit, packed data rows of the four families, every stored odd field whose four
arrays are rational, every profile, row and node (scope: all).

* `laterVar`: the program variable of the factor `t`.
* `OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_later`: for `t < 29`, the variable
  `laterVar t` of the program is within `ν t (2 · 2^-62 + 2^-124) + νΔ t + τ` of the exact variable
  and at most `ν t + νΔ t` plus this error in absolute value.

## Relations

The cases are `OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_0` to `_28`
(`EigenResidual.FactorChain`); the norms are `eigenTableNorm` (`EigenResidual.TableNorms`).
`EigenResidual.NodeVars` uses the statement for the November rows.

## What stays open

The bounds `ν`, `νΔ` and the rational arrays are hypotheses here. For the November eigenfunction
they are in `EigenResidual.EigenNorms` and `EigenArrays`.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig CAS.Analysis
open NavierStokes.Nonuniqueness.Exact.Residual

variable {Lp L P : ℕ} {T : ThetaTables Lp P} {O : OddTables L}

/-- The program variable of the factor `t` of the stored odd field: `t + 14` for the 26 factors of
the columns `l ≥ 1` and of the swirl, `t + 24` for the three factors of the pressure. -/
def laterVar (t : ℕ) : ℕ := cond (Nat.blt t 26) (t + 14) (t + 24)

/-- **The 29 program variables of the stored odd field against the exact ones.** For sound tables
that fit, packed data rows, a stored odd field whose later radial, later polar, swirl and pressure
arrays are rational, and bounds `ν t`, `νΔ t` of `eigenTableNorm` of the arrays of the data rows and
of the differences of the arrays of the field and the data rows: for `t < 29` the variable
`laterVar t` of the program at the row `j` and the node `n ≤ P` is within
`ν t (2 · 2^-62 + 2^-124) + νΔ t + τ` of the exact variable, and at most `ν t + νΔ t` plus this
error in absolute value. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_later (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    (hpol : PackedData L (M + 1) polRow) (hsw : PackedData L M swRow)
    (hpr : PackedData L M prRow) {τ : ℝ} (hτ : T.rowErr ≤ τ)
    (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ} (A : CandidateCoefficients Np Kp)
    {aR aS aP : Fin M → Fin L → ℚ} {bP : Fin (M + 1) → Fin L → ℚ}
    (hR : B.laterRadial = fun m l ↦ (aR m l : ℝ))
    (hP : B.laterPolar = fun m l ↦ (bP m l : ℝ))
    (hS : B.swirl = fun m l ↦ (aS m l : ℝ)) (hA : B.pressure = fun m l ↦ (aP m l : ℝ))
    (Mp : ℕ) (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1)
    {ν νΔ : ℕ → ℝ}
    (hν : ∀ t < 29, eigenTableNorm (dataArray L M radRow) (dataArray L (M + 1) polRow)
      (dataArray L M swRow) (dataArray L M prRow) t ≤ ν t)
    (hΔ : ∀ t < 29, eigenTableNorm (aR - dataArray L M radRow)
      (bP - dataArray L (M + 1) polRow) (aS - dataArray L M swRow)
      (aP - dataArray L M prRow) t ≤ νΔ t) {t : ℕ} (ht : t < 29) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) (laterVar t) -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) (laterVar t)| ≤
        ν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ t + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) (laterVar t)| ≤
        ν t + νΔ t + (ν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ t + τ) := by
  interval_cases t
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_0 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ B A
      hR Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 0 (by norm_num))
      (hΔ 0 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_1 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ B A
      hR Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 1 (by norm_num))
      (hΔ 1 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_2 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ B A
      hR Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 2 (by norm_num))
      (hΔ 2 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_3 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ B A
      hR Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 3 (by norm_num))
      (hΔ 3 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_4 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ B A
      hR Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 4 (by norm_num))
      (hΔ 4 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_5 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ B A
      hR Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 5 (by norm_num))
      (hΔ 5 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_6 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ B A
      hR Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 6 (by norm_num))
      (hΔ 6 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_7 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ B A
      hR Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 7 (by norm_num))
      (hΔ 7 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_8 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ B A
      hP Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 8 (by norm_num))
      (hΔ 8 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_9 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ B A
      hP Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 9 (by norm_num))
      (hΔ 9 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_10 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ B A
      hP Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 10 (by norm_num))
      (hΔ 10 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_11 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ B A
      hP Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 11 (by norm_num))
      (hΔ 11 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_12 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ B A
      hP Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 12 (by norm_num))
      (hΔ 12 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_13 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ B A
      hP Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 13 (by norm_num))
      (hΔ 13 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_14 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ B A
      hP Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 14 (by norm_num))
      (hΔ 14 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_15 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ B A
      hS Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 15 (by norm_num))
      (hΔ 15 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_16 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ B A
      hS Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 16 (by norm_num))
      (hΔ 16 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_17 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ B A
      hS Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 17 (by norm_num))
      (hΔ 17 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_18 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ B A
      hS Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 18 (by norm_num))
      (hΔ 18 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_19 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ B A
      hS Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 19 (by norm_num))
      (hΔ 19 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_20 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ B A
      hS Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 20 (by norm_num))
      (hΔ 20 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_21 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ B A
      hS Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 21 (by norm_num))
      (hΔ 21 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_22 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ B A
      hS Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 22 (by norm_num))
      (hΔ 22 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_23 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ B A
      hR Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 23 (by norm_num))
      (hΔ 23 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_24 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ B A
      hP Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 24 (by norm_num))
      (hΔ 24 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_25 hT hL hF hM hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ B A
      hS Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 25 (by norm_num))
      (hΔ 25 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_26 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpr hτ B A
      hA Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 26 (by norm_num))
      (hΔ 26 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_27 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpr hτ B A
      hA Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 27 (by norm_num))
      (hΔ 27 (by norm_num))
  · exact hO.abs_eigenExactVars_sub_eigenProgramVars_28 hT hL hF hRb hN hlit hwords
      (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpr hτ B A
      hA Mp pRad pPol pSw pPr a0Row b0Row j hn _ rfl (hν 28 (by norm_num))
      (hΔ 28 (by norm_num))

end NavierStokes.Nonuniqueness.Exact.EigenResidual
