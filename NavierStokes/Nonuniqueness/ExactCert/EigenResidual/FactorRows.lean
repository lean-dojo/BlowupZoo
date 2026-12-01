/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ExactVars
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Chain

/-!
# The program variables of the eigenpair residual against the exact variables

## Motivation

The row check of the certificate of (4.66) bounds sums of the node formulas at the 53 program
variables `eigenProgramVars`. The residual is the node formulas at the 53 exact variables
`eigenExactVars`. How far is a program variable from its exact variable, and how large is it?

## The idea

The program variables come in five groups, and each group has its own argument.

* The variables `0` to `3` are the stored words of `sin β_j`, `cos β_j`, `sin θ_n`, `cos θ_n`,
  which are within `2^-62` of the exact numbers.
* The variables `4` to `13` are ten of the 26 factor rows of the profile. They are the node
  variables of the certificate of (4.65), and its chain bounds them
  (`ThetaTables.Sound.abs_exactNodeVars_sub_chainNodeVars_le`).
* The variables `14` to `39` and `50` to `52` are the 29 factor rows of the stored odd field.
  Each row is the slot of a packed sum. If the exact variable `E` is within `νΔ` of the value
  of a table, the table has `ℓ¹` norm at most `ν`, and the row is within `τ` of the table with
  the stored modes, then the row is within `ν ε + νΔ + τ` of `E`, with
  `ε = 2 · 2^-62 + 2^-124` (`abs_sub_row_le_of_table`). This is the argument of the chain of
  (4.65) for one table.
* The variables `40` to `49`, the ten numbers of column 0, are not treated here.

## Main results

All for sound tables `T : ThetaTables Lp P` of the profile, every mesh `N` in `β` with its
literal, all rows of the program, every row `j` and every node `n ≤ P` (scope: all).

* `scaledVars_eigenNodeVars_zero`, `_one`, `_two`, `_three`: the first four variables of a
  pair map `eigenNodeVars` are its words without the offset, over `2^62`.
* `scaledVars_eigenProgramVars_profile`, `scaledVars_eigenProgramVars_later`,
  `scaledVars_eigenProgramVars_pressure`: the variables `t + 4` (`t < 10`), `t + 14`
  (`t < 26`) and `s + 50` (`s < 3`) of the program are slots of the factor rows.
* `abs_eigenExactVars_sub_eigenProgramVars_trig`: the variables `0` to `3`.
* `abs_eigenExactVars_sub_eigenProgramVars_profile`: the variables `4` to
  `13`, with the errors `chainErrOf` and the sizes `chainBoundOf` of the chain of (4.65) at the
  index `profileFactor t + 4`.
* `abs_sub_row_le_of_table` (all tables with rational coefficients): the argument for one
  factor row.

## Relations

This is the twin of `ThetaTables.Sound.abs_exactNodeVars_sub_chainNodeVars_le`
(`ExactCert/Residual/Chain.lean`), which it uses for the profile. The exact variables are
`eigenExactVars` with `eigenExactVars_profile` (`EigenResidual.ExactVars`), the program
variables `eigenProgramVars` (`EigenResidual.Program`) on the pair map `eigenNodeVars` with
`scaledVars_eigenNodeVars_row` and `scaledVars_eigenNodeVars_pressure`
(`EigenResidual.RowCheck`). The hypothesis on the row of `abs_sub_row_le_of_table` is what
`OddTables.Sound.abs_approxEval_sub_eigenRow_0` to `_28` (`EigenResidual.FactorErrors`) prove.
The two theorems of `EigenResidual.Assembly` take the sizes and the errors of all 53 variables.

## What stays open

* For the 29 factors of the stored odd field, the hypothesis `hE` of `abs_sub_row_le_of_table`
  (the exact variable is within `νΔ` of the value of the table of the data rows) is not proved
  here. `EigenResidual.ExactTables` proves it from rational arrays of the stored odd field and
  the `ℓ¹` norm of the table of the difference of the arrays, and `EigenResidual.FactorChain`
  puts the steps together.
* The angles are written `j π / (2 N)` and `n π / (2 P)` as in the chain of (4.65). The
  theorems of `EigenResidual.Assembly` write the first as `j π / ((2 N : ℕ) : ℝ)`.
* The ten numbers of column 0 are in `EigenResidual.FirstScalars`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig CAS.Analysis
open NavierStokes.Nonuniqueness.Exact.Residual

/-! ### The words of the angles in a pair map -/

/-- The variable `0` of a pair map is the word of `sin β` without its offset, over `2^62`. -/
theorem scaledVars_eigenNodeVars_zero (sb cb : ℕ) (st ct F c0 : ℕ → ℕ) (n : ℕ) :
    scaledVars (eigenNodeVars sb cb st ct F c0 n) 0 = ((sb : ℝ) - 2 ^ 63) / 2 ^ 62 := by
  have hs : eigenScale 0 = 62 := by
    unfold eigenScale
    rw [ite_eq_left (by omega)]
  have hx : eigenNodeVars sb cb st ct F c0 n 0 = (sb, 2 ^ 63) := rfl
  rw [scaledVars, hs, hx]
  simp only [pairValue]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- The variable `1` of a pair map is the word of `cos β` without its offset, over `2^62`. -/
theorem scaledVars_eigenNodeVars_one (sb cb : ℕ) (st ct F c0 : ℕ → ℕ) (n : ℕ) :
    scaledVars (eigenNodeVars sb cb st ct F c0 n) 1 = ((cb : ℝ) - 2 ^ 63) / 2 ^ 62 := by
  have hs : eigenScale 1 = 62 := by
    unfold eigenScale
    rw [ite_eq_left (by omega)]
  have hx : eigenNodeVars sb cb st ct F c0 n 1 = (cb, 2 ^ 63) := rfl
  rw [scaledVars, hs, hx]
  simp only [pairValue]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- The variable `2` of a pair map is the word of `sin θ_n` without its offset, over `2^62`. -/
theorem scaledVars_eigenNodeVars_two (sb cb : ℕ) (st ct F c0 : ℕ → ℕ) (n : ℕ) :
    scaledVars (eigenNodeVars sb cb st ct F c0 n) 2 = ((st n : ℝ) - 2 ^ 63) / 2 ^ 62 := by
  have hs : eigenScale 2 = 62 := by
    unfold eigenScale
    rw [ite_eq_left (by omega)]
  have hx : eigenNodeVars sb cb st ct F c0 n 2 = (st n, 2 ^ 63) := rfl
  rw [scaledVars, hs, hx]
  simp only [pairValue]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- The variable `3` of a pair map is the word of `cos θ_n` without its offset, over `2^62`. -/
theorem scaledVars_eigenNodeVars_three (sb cb : ℕ) (st ct F c0 : ℕ → ℕ) (n : ℕ) :
    scaledVars (eigenNodeVars sb cb st ct F c0 n) 3 = ((ct n : ℝ) - 2 ^ 63) / 2 ^ 62 := by
  have hs : eigenScale 3 = 62 := by
    unfold eigenScale
    rw [ite_eq_left (by omega)]
  have hx : eigenNodeVars sb cb st ct F c0 n 3 = (ct n, 2 ^ 63) := rfl
  rw [scaledVars, hs, hx]
  simp only [pairValue]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-! ### The factor rows in the program variables -/

variable {Lp L P : ℕ}

/-- The variable `t + 4` of the program, `t < 10`, is slot `n` of the factor row
`profileFactor t` of the profile, over `2^244`. For all tables and rows. -/
theorem scaledVars_eigenProgramVars_profile (T : ThetaTables Lp P) (O : OddTables L)
    (N Mp M lit : ℕ) (pRad pPol pSw pPr radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ)
    (j n : ℕ) {t : ℕ} (ht : t < 10) :
    scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow
        a0Row b0Row j n) (t + 4) =
      (signedSlot 352 n (T.programRow N Mp lit pRad pPol pSw pPr j (profileFactor t)) : ℝ) /
        2 ^ 244 := by
  rw [eigenProgramVars, scaledVars_eigenNodeVars_row _ _ _ _ _ _ _ (show t < 36 by omega),
    show Nat.blt t 10 = true from Nat.blt_eq.mpr ht, Bool.cond_true]

/-- The variable `t + 14` of the program, `t < 26`, is slot `n` of the factor row `t` of the
stored odd field, over `2^244`. For all tables and rows. -/
theorem scaledVars_eigenProgramVars_later (T : ThetaTables Lp P) (O : OddTables L)
    (N Mp M lit : ℕ) (pRad pPol pSw pPr radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ)
    (j n : ℕ) {t : ℕ} (ht : t < 26) :
    scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow
        a0Row b0Row j n) (t + 14) =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j t) : ℝ) /
        2 ^ 244 := by
  have h10 : Nat.blt (t + 10) 10 = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  rw [eigenProgramVars, show t + 14 = t + 10 + 4 by omega,
    scaledVars_eigenNodeVars_row _ _ _ _ _ _ _ (show t + 10 < 36 by omega), h10,
    Bool.cond_false, Nat.add_sub_cancel]

/-- The variable `s + 50` of the program, `s < 3`, is slot `n` of the factor row `s + 26` of
the stored odd field (the pressure), over `2^244`. For all tables and rows. -/
theorem scaledVars_eigenProgramVars_pressure (T : ThetaTables Lp P) (O : OddTables L)
    (N Mp M lit : ℕ) (pRad pPol pSw pPr radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ)
    (j n : ℕ) {s : ℕ} (hs : s < 3) :
    scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow prRow
        a0Row b0Row j n) (s + 50) =
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j (s + 26)) : ℝ) /
        2 ^ 244 := by
  have h10 : Nat.blt (s + 36) 10 = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  rw [eigenProgramVars, show s + 50 = s + 36 + 14 by omega,
    scaledVars_eigenNodeVars_pressure _ _ _ _ _ _ _ (show 36 ≤ s + 36 by omega)
      (show s + 36 < 39 by omega), h10, Bool.cond_false, show s + 36 - 10 = s + 26 by omega]

/-! ### The words of the angles -/

variable {T : ThetaTables Lp P}

/-- **The words of the angles in the program against the exact sines and cosines.** For sound
tables with `P` panels and a literal of mesh `N` that holds `trigTable N 62`, the variables
`0` to `3` of the program at `(j, n)` are within `2^-62` of `sin β_j`, `cos β_j`, `sin θ_n`,
`cos θ_n`, and at most `1 + 2^-62` in absolute value. For all stored odd fields, profiles and
rows. -/
theorem abs_eigenExactVars_sub_eigenProgramVars_trig (hT : T.Sound)
    {M Np Kp : ℕ} (B : Eigenpair.CandidateCoefficients M L) (A : CandidateCoefficients Np Kp)
    (O : OddTables L) {N lit : ℕ} (hN : 0 < N) {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k) (Mp : ℕ)
    (pRad pPol pSw pPr radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ) (j n : ℕ) {v : ℕ}
    (hv : v < 4) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) v -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) v| ≤ 1 / 2 ^ 62 ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) v| ≤ 1 + 1 / 2 ^ 62 := by
  set β : ℝ := (j : ℝ) * Real.pi / (2 * N)
  set θ : ℝ := (n : ℝ) * Real.pi / (2 * P)
  have hA := abs_betaModesOf_sub_le hN hlit hwords j
  have hB := hT.abs_modes_sub_le n
  have pack : ∀ {e a ε K : ℝ}, |e - a| ≤ ε → |e| ≤ K → |e - a| ≤ ε ∧ |a| ≤ K + ε := by
    intro e a ε K h1 h2
    refine ⟨h1, ?_⟩
    have := abs_sub_abs_le_abs_sub a e
    rw [abs_sub_comm] at h1
    linarith
  interval_cases v
  · have e0 : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow
        swRow prRow a0Row b0Row j n) 0 = betaModesOf N lit j 1 1 := by
      rw [eigenProgramVars, scaledVars_eigenNodeVars_zero]
      rfl
    have h := hA 1 1
    simp only [Nat.cast_one, one_mul, trigMode_one] at h
    rw [e0]
    change |Real.sin β - _| ≤ _ ∧ _
    exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_sin_le_one β)
  · have e0 : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow
        swRow prRow a0Row b0Row j n) 1 = betaModesOf N lit j 0 1 := by
      rw [eigenProgramVars, scaledVars_eigenNodeVars_one]
      rfl
    have h := hA 0 1
    simp only [Nat.cast_one, one_mul, trigMode_zero] at h
    rw [e0]
    change |Real.cos β - _| ≤ _ ∧ _
    exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_cos_le_one β)
  · have e0 : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow
        swRow prRow a0Row b0Row j n) 2 = betaModesOf P T.lit n 1 1 := by
      rw [eigenProgramVars, scaledVars_eigenNodeVars_two]
      rfl
    have h := hB 1 1
    simp only [Nat.cast_one, one_mul, trigMode_one] at h
    rw [e0]
    change |Real.sin θ - _| ≤ _ ∧ _
    exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_sin_le_one θ)
  · have e0 : scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow
        swRow prRow a0Row b0Row j n) 3 = betaModesOf P T.lit n 0 1 := by
      rw [eigenProgramVars, scaledVars_eigenNodeVars_three]
      rfl
    have h := hB 0 1
    simp only [Nat.cast_one, one_mul, trigMode_zero] at h
    rw [e0]
    change |Real.cos θ - _| ≤ _ ∧ _
    exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_cos_le_one θ)

/-! ### The profile -/

/-- **The factor rows of the profile in the program against the exact variables.** For sound
tables, the variable `t + 4` of the program at `(j, n)`, `t < 10` and `n ≤ P`, is within
`chainErrOf τ ν νΔ (profileFactor t + 4)` of the exact variable and at most
`chainBoundOf τ ν νΔ (profileFactor t + 4)` in absolute value, under the hypotheses of the
chain of (4.65) on the profile `A`, its data rows and the `ℓ¹` norms `ν`, `νΔ` of its factor
tables. For all stored odd fields and their rows. -/
theorem abs_eigenExactVars_sub_eigenProgramVars_profile (hT : T.Sound)
    {M Mp : ℕ} (B : Eigenpair.CandidateCoefficients M L) (A : CandidateCoefficients Mp Lp)
    (O : OddTables L) {N lit : ℕ} (hN : 0 < N) {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k) (hMp : Mp < 2 ^ 14)
    (hRb : (Mp + 1) * ((2 * Mp + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {pRad pPol pSw pPr : ℕ → ℕ}
    (hrad : PackedData Lp Mp pRad) (hpol : PackedData Lp (Mp + 1) pPol)
    (hsw : PackedData Lp Mp pSw) (hpr : PackedData Lp Mp pPr) {aR aS aP : Fin Mp → Fin Lp → ℚ}
    (hR : A.radial = fun m l ↦ (aR m l : ℝ)) (hS : A.swirl = fun m l ↦ (aS m l : ℝ))
    (hP : A.pressure = fun m l ↦ (aP m l : ℝ))
    (hRr : ∀ m l, |(aR m l : ℝ) - (dataArray Lp Mp pRad m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hSr : ∀ m l, |(aS m l : ℝ) - (dataArray Lp Mp pSw m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hPr : ∀ m l, |(aP m l : ℝ) - (dataArray Lp Mp pPr m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hstencil : ∀ m : Fin (Mp + 1), polarStencilCheck 224 224 Mp Lp pRad pPol m = true)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (ν νΔ : ℕ → ℝ)
    (hν : ∀ t < 26, (factorTable (dataArray Lp Mp pRad) (dataArray Lp (Mp + 1) pPol)
      (dataArray Lp Mp pSw) (dataArray Lp Mp pPr) t).2.2.l1Norm ≤ ν t)
    (hΔ : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin Mp → Fin Lp → ℚ) (ΔP : Fin (Mp + 1) → Fin Lp → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔP m l : ℝ)| ≤ (Mp + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (factorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ νΔ t)
    (radRow polRow swRow prRow a0Row b0Row : ℕ → ℕ) (j : ℕ) {n : ℕ} (hn : n < P + 1) {t : ℕ}
    (ht : t < 10) :
    |eigenExactVars B A ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) (t + 4) -
        scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) (t + 4)| ≤ chainErrOf τ ν νΔ (profileFactor t + 4) ∧
      |scaledVars (eigenProgramVars T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
          prRow a0Row b0Row j n) (t + 4)| ≤ chainBoundOf τ ν νΔ (profileFactor t + 4) := by
  have hv : profileFactor t + 4 < 30 := by
    interval_cases t <;> decide
  have h2 : scaledNodeVars (T.chainNodeVars N Mp lit pRad pPol pSw pPr j n)
      (profileFactor t + 4) =
        (signedSlot 352 n (T.programRow N Mp lit pRad pPol pSw pPr j (profileFactor t)) : ℝ) /
          2 ^ 244 := by
    simp [scaledNodeVars, ThetaTables.chainNodeVars, residualNodeVars_add_four, pairValue,
      signedSlot]
  rw [eigenExactVars_profile B A _ _ ht,
    scaledVars_eigenProgramVars_profile T O N Mp M lit pRad pPol pSw pPr radRow polRow swRow
      prRow a0Row b0Row j n ht, ← h2]
  exact hT.abs_exactNodeVars_sub_chainNodeVars_le A hN hlit hwords hMp hRb hrad hpol hsw hpr
    hR hS hP hRr hSr hPr hstencil hτ ν νΔ hν hΔ j hn hv

/-! ### One factor row of the stored odd field -/

/-- **A packed row against an exact value, through one table.** Let `F` be a table with
rational coefficients, `A`, `B` modes within `2^-62` of the cosines and sines of the multiples
of `β` and `θ`, `E` a number within `νΔ` of the value of `F` at `(β, θ)`, `ν` a bound of the
`ℓ¹` norm of `F`, and `r` a number within `τ` of the value of `F` with the modes `A`, `B`.
Then `r` is within `ν (2 · 2^-62 + 2^-124) + νΔ + τ` of `E`, and `|r|` is at most
`ν + νΔ` plus this error. For all degrees. -/
theorem abs_sub_row_le_of_table {Mβ Mθ : ℕ} (F : TrigPoly2 Mβ Mθ ℚ) (β θ : ℝ)
    (A B : Fin 2 → ℕ → ℝ)
    (hA : ∀ (i : Fin 2) (k : ℕ), |A i k - trigMode i ((k : ℝ) * β)| ≤ 1 / 2 ^ 62)
    (hB : ∀ (i : Fin 2) (k : ℕ), |B i k - trigMode i ((k : ℝ) * θ)| ≤ 1 / 2 ^ 62)
    {E r ν νΔ τ : ℝ} (hE : |E - F.eval β θ| ≤ νΔ) (hν : F.l1Norm ≤ ν)
    (hr : |F.approxEval A B - r| ≤ τ) :
    |E - r| ≤ ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ ∧
      |r| ≤ ν + νΔ + (ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ + τ) := by
  have e2 := (abs_eval_sub_approxEval_le F β θ A B (fun i k ↦ hA i k) (fun i k ↦ hB i k)).trans
    (show F.l1Norm * (1 / 2 ^ 62 + 1 / 2 ^ 62 + 1 / 2 ^ 62 * (1 / 2 ^ 62)) ≤
      ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) by
        rw [show (1 : ℝ) / 2 ^ 62 + 1 / 2 ^ 62 + 1 / 2 ^ 62 * (1 / 2 ^ 62) =
          2 / 2 ^ 62 + 1 / 2 ^ 124 by norm_num]
        exact mul_le_mul_of_nonneg_right hν (by positivity))
  have e4 := (abs_eval_le_l1Norm F β θ).trans hν
  have h5 : |E - r| ≤ νΔ + ν * (2 / 2 ^ 62 + 1 / 2 ^ 124) + τ := by
    calc |E - r| = |(E - F.eval β θ) + (F.eval β θ - F.approxEval A B) +
          (F.approxEval A B - r)| := by ring_nf
      _ ≤ |E - F.eval β θ| + |F.eval β θ - F.approxEval A B| + |F.approxEval A B - r| :=
          abs_add_three _ _ _
      _ ≤ _ := by linarith
  have h6 : |E| ≤ ν + νΔ := by
    have := abs_sub_abs_le_abs_sub E (F.eval β θ)
    linarith
  refine ⟨by linarith, ?_⟩
  have h7 := abs_sub_abs_le_abs_sub r E
  rw [abs_sub_comm] at h7
  linarith

end NavierStokes.Nonuniqueness.Exact.EigenResidual
