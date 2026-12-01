/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FactorVars
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ExactTables

/-!
# The 29 variables of the stored odd field: the program against the exact variables

## Motivation

The two theorems that turn the row checks into a bound of the residual and of the mass take the
errors and the sizes of the 53 program variables. What are they for the 29 variables of the columns
`l ≥ 1`, of the swirl and of the pressure of the stored odd field?

## The idea

The exact variable is the value of the table of a rational array of the stored odd field
(`eigenExactVars_eq_eval_0` to `_28`). The array is close to the data rows, so this value is within
`νΔ` of the value of the table of the data rows, where `νΔ` bounds the `ℓ¹` norm of the table of the
difference (`abs_eigenExactVars_sub_eval_le_0` to `_28`). The program variable is within
`ν (2 · 2^-62 + 2^-124) + νΔ + τ` of any such number, where `ν` bounds the `ℓ¹` norm of the table of
the data rows and `τ` the row error (`OddTables.Sound.abs_sub_eigenProgramVars_0` to `_28`).

## Main results

All for sound tables `O : OddTables L` and `T : ThetaTables Lp P` with `L ≤ Lp` and
`O.Fits T Kc Kq`, every mesh `N` whose literal holds `trigTable N 62`, every `M` with
`(M + 1) (2M + 3)^2 2^63 < 2^98`, packed data rows, every stored odd field whose array is rational,
every profile, every row `j` and every node `n ≤ P` (scope: all); the factors with a quotient in `β`
for `M < 2^14`.

* `OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_0` to `_28`: the error and the size of
  the program variables `14` to `39` and `50` to `52`.

## Relations

This is the twin, for one factor at a time, of the part for the 26 factors of
`ThetaTables.Sound.abs_exactNodeVars_sub_chainNodeVars_le` (`ExactCert/Residual/Chain.lean`). The
statements are the hypotheses `hX` and `he` of `integral_inner_rawResidual_le_of_rowChecks` and
`le_integral_inner_cartesianVelocity_of_rowChecks` (`EigenResidual.Assembly`) for these 29
variables, with the angles written `j π / (2 N)` and `n π / (2 P)`.

## What stays open

The `ℓ¹` norms `ν` and `νΔ` and the rational arrays of the stored odd field are hypotheses here.
`EigenResidual.TableNorms` and `NormSums` bound the norms, `EigenResidual.EigenArrays` gives the
arrays of the November eigenpair, and `EigenResidual.FactorJoin` states the 29 theorems as one.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig CAS.Analysis
open NavierStokes.Nonuniqueness.Exact.Residual

variable {Lp L P : ℕ} {T : ThetaTables Lp P} {O : OddTables L}

/-- The program variable `14` (`V0`, the factor row `0`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_0 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M radRow)
    (hν : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.radialTable r)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.radialTable (aR - r))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 14 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 14| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 14| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_0 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_0 B A h _ hΔ _ _) hν

/-- The program variable `15` (`V0b`, the factor row `1`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_1 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M radRow)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable r).dβ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable (aR - r)).dβ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 15 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 15| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 15| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_1 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_1 B A h _ hΔ _ _) hν

/-- The program variable `16` (`V0bb`, the factor row `2`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_2 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M radRow)
    (hν : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.radialTable r).dβ).dβ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.radialTable (aR - r)).dβ).dβ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 16 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 16| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 16| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_2 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_2 B A h _ hΔ _ _) hν

/-- The program variable `17` (`V0t`, the factor row `3`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_3 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M radRow)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable r).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable (aR - r)).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 17 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 17| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 17| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_3 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_3 B A h _ hΔ _ _) hν

/-- The program variable `18` (`Q0`, the factor row `4`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_4 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M radRow)
    (hν : TrigPoly2.l1Norm
        (divSinβ (Eigenpair.SineTrig.radialTable r))
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (divSinβ (Eigenpair.SineTrig.radialTable (aR - r)))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 18 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 18| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 18| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_4 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_4 B A h _ hΔ _ _) hν

/-- The program variable `19` (`Q0t`, the factor row `5`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_5 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M radRow)
    (hν : TrigPoly2.l1Norm
        ((divSinβ (Eigenpair.SineTrig.radialTable r)).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((divSinβ (Eigenpair.SineTrig.radialTable (aR - r))).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 19 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 19| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 19| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_5 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_5 B A h _ hΔ _ _) hν

/-- The program variable `20` (`Z`, the factor row `6`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_6 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M radRow)
    (hν : TrigPoly2.l1Norm
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable r)).dθ))
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (aR - r))).dθ))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 20 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 20| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 20| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_6 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_6 B A h _ hΔ _ _) hν

/-- The program variable `21` (`Zt`, the factor row `7`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_7 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M radRow)
    (hν : TrigPoly2.l1Norm
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable r)).dθ)).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (aR - r))).dθ)).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 21 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 21| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 21| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_7 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_7 B A h _ hΔ _ _) hν

/-- The program variable `22` (`V1`, the factor row `8`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_8 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin (M + 1) → Fin L → ℚ) (hr : r = dataArray L (M + 1) polRow)
    (hν : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.polarTable r)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.polarTable (bP - r))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 22 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 22| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 22| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_8 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_8 B A h _ hΔ _ _) hν

/-- The program variable `23` (`V1b`, the factor row `9`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_9 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin (M + 1) → Fin L → ℚ) (hr : r = dataArray L (M + 1) polRow)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable r).dβ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable (bP - r)).dβ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 23 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 23| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 23| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_9 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_9 B A h _ hΔ _ _) hν

/-- The program variable `24` (`V1bb`, the factor row `10`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_10 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin (M + 1) → Fin L → ℚ) (hr : r = dataArray L (M + 1) polRow)
    (hν : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.polarTable r).dβ).dβ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.polarTable (bP - r)).dβ).dβ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 24 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 24| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 24| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_10 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_10 B A h _ hΔ _ _) hν

/-- The program variable `25` (`V1t`, the factor row `11`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_11 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin (M + 1) → Fin L → ℚ) (hr : r = dataArray L (M + 1) polRow)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable r).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable (bP - r)).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 25 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 25| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 25| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_11 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_11 B A h _ hΔ _ _) hν

/-- The program variable `26` (`W1`, the factor row `12`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_12 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin (M + 1) → Fin L → ℚ) (hr : r = dataArray L (M + 1) polRow)
    (hν : TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable r)))
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (bP - r))))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 26 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 26| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 26| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_12 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_12 B A h _ hΔ _ _) hν

/-- The program variable `27` (`W1t`, the factor row `13`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_13 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin (M + 1) → Fin L → ℚ) (hr : r = dataArray L (M + 1) polRow)
    (hν : TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable r))).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (bP - r)))).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 27 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 27| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 27| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_13 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_13 B A h _ hΔ _ _) hν

/-- The program variable `28` (`W1tt`, the factor row `14`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_14 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin (M + 1) → Fin L → ℚ) (hr : r = dataArray L (M + 1) polRow)
    (hν : TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable r))).dθ).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (bP - r)))).dθ).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 28 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 28| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 28| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_14 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_14 B A h _ hΔ _ _) hν

/-- The program variable `29` (`V2`, the factor row `15`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_15 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M swRow)
    (hν : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.swirlTable r)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.swirlTable (aS - r))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 29 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 29| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 29| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_15 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_15 B A h _ hΔ _ _) hν

/-- The program variable `30` (`V2b`, the factor row `16`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_16 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M swRow)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable r).dβ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable (aS - r)).dβ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 30 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 30| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 30| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_16 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_16 B A h _ hΔ _ _) hν

/-- The program variable `31` (`V2bb`, the factor row `17`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_17 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M swRow)
    (hν : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.swirlTable r).dβ).dβ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.swirlTable (aS - r)).dβ).dβ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 31 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 31| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 31| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_17 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_17 B A h _ hΔ _ _) hν

/-- The program variable `32` (`V2t`, the factor row `18`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_18 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M swRow)
    (hν : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable r).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable (aS - r)).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 32 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 32| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 32| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_18 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_18 B A h _ hΔ _ _) hν

/-- The program variable `33` (`V2q`, the factor row `19`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_19 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M swRow)
    (hν : TrigPoly2.l1Norm
        (divSinθ (Eigenpair.SineTrig.swirlTable r))
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (divSinθ (Eigenpair.SineTrig.swirlTable (aS - r)))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 33 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 33| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 33| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_19 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_19 B A h _ hΔ _ _) hν

/-- The program variable `34` (`W2`, the factor row `20`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_20 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M swRow)
    (hν : TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable r)))
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (aS - r))))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 34 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 34| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 34| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_20 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_20 B A h _ hΔ _ _) hν

/-- The program variable `35` (`W2t`, the factor row `21`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_21 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M swRow)
    (hν : TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable r))).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (aS - r)))).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 35 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 35| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 35| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_21 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_21 B A h _ hΔ _ _) hν

/-- The program variable `36` (`W2tt`, the factor row `22`) against the exact variable of a stored
odd field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms
of the table of the array `r` of the data rows and of the table of the difference of the array of
the field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_22 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M swRow)
    (hν : TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable r))).dθ).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (aS - r)))).dθ).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 36 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 36| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 36| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_22 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_22 B A h _ hΔ _ _) hν

/-- The program variable `37` (`D0`, the factor row `23`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_23 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M radRow)
    (hν : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.radialTable r))
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.radialTable (aR - r)))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 37 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 37| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 37| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_23 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hrad hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_23 B A h _ hΔ _ _) hν

/-- The program variable `38` (`D1`, the factor row `24`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_24 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin (M + 1) → Fin L → ℚ) (hr : r = dataArray L (M + 1) polRow)
    (hν : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.polarTable r))
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.polarTable (bP - r)))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 38 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 38| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 38| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_24 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpol hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_24 B A h _ hΔ _ _) hν

/-- The program variable `39` (`D2`, the factor row `25`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_25 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M swRow)
    (hν : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.swirlTable r))
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.swirlTable (aS - r)))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 39 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 39| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 39| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_25 hT hL hF hM hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hsw hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_25 B A h _ hΔ _ _) hν

/-- The program variable `50` (`P`, the factor row `26`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_26 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aP : Fin M → Fin L → ℚ}
    (h : B.pressure = fun m l ↦ (aP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M prRow)
    (hν : TrigPoly2.l1Norm
        (FiniteRank.OddTrig.pressureTable r)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        (FiniteRank.OddTrig.pressureTable (aP - r))
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 50 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 50| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 50| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_26 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpr hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_26 B A h _ hΔ _ _) hν

/-- The program variable `51` (`Pb`, the factor row `27`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_27 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aP : Fin M → Fin L → ℚ}
    (h : B.pressure = fun m l ↦ (aP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M prRow)
    (hν : TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable r).dβ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable (aP - r)).dβ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 51 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 51| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 51| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_27 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpr hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_27 B A h _ hΔ _ _) hν

/-- The program variable `52` (`Pt`, the factor row `28`) against the exact variable of a stored odd
field with a rational array: the error and the size, from bounds `ν` and `νΔ` of the `ℓ¹` norms of
the table of the array `r` of the data rows and of the table of the difference of the array of the
field and `r`. -/
theorem OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_28 (hO : O.Sound)
    (hT : T.Sound) (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98) (hN : 0 < N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (B : Eigenpair.CandidateCoefficients M L) {Np Kp : ℕ}
    (A : CandidateCoefficients Np Kp) {aP : Fin M → Fin L → ℚ}
    (h : B.pressure = fun m l ↦ (aP m l : ℝ)) (Mp : ℕ)
    (pRad pPol pSw pPr a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {ν νΔ : ℝ}
    (r : Fin M → Fin L → ℚ) (hr : r = dataArray L M prRow)
    (hν : TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable r).dθ)
        ≤ ν)
    (hΔ : TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable (aP - r)).dθ)
        ≤ νΔ) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) 52 -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 52| ≤
        ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) 52| ≤
        ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  subst hr
  exact hO.abs_sub_eigenProgramVars_28 hT hL hF hRb hN hlit hwords
    (radRow := radRow) (polRow := polRow) (swRow := swRow) (prRow := prRow) hpr hτ Mp
    pRad pPol pSw pPr a0Row b0Row j hn
    (abs_eigenExactVars_sub_eval_le_28 B A h _ hΔ _ _) hν

end NavierStokes.Nonuniqueness.Exact.EigenResidual
