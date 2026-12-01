/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Chain

/-!
# Level 8's residual chain is a case of the general one

## Motivation

The modules of this folder state the residual program for tables with `L` angular modes and `P`
panels, and they say that this is the general form of level 8's program for 150 modes and 612
panels. Is it? Are level 8's own tables such tables, and does level 8's theorem follow from the
general one?

## The idea

`level8Tables` puts level 8's stored rows into the structure `ThetaTables 150 612`: the
trigonometric literal of mesh 612, the conversion rows in slots of 840 bits, the quotient rows in
slots of 856 bits with the bound `2^618`, the swirl and identity rows, the stored cosine and sine
rows, and the weight bounds. The fields of `ThetaTables.Sound` are then the statements of level
8's certificate modules, so `level8Tables_sound` needs no new check of a table. The twelve
inequalities between the widths are decided by the kernel.

With these tables the general program is level 8's program. The parameters of every factor
agree by unfolding (`residualFactorSpec_eq_programSpec`), hence the factor rows
(`residualFactorRow_eq_programRow`). The row check, the data arrays and the factor tables agree
by the links of the general modules. The row error `151 · 2^17 · 2^63 / 2^244` of the tables is
below level 8's `2^-156` (`level8Tables_rowErr_le`), and level 8's errors and bounds of the node
variables are the general ones at `τ = 2^-156` (`chainErr_eq_chainErrOf`,
`chainBound_eq_chainBoundOf`). So the general theorem at `level8Tables` has exactly the
hypotheses and the conclusion of level 8's theorem.

## Main results

* `level8Tables` (one example): level 8's tables as `ThetaTables 150 612`.
* `level8Tables_sound` (one example): they satisfy `ThetaTables.Sound`.
* `residualFactorSpec_eq_programSpec`, `residualFactorRow_eq_programRow` (family: every `N`,
  `M`, literal and data rows): level 8's program is the general program on `level8Tables`.
* `level8_compactifiedResidualEnergy_le_of_residualRowChecks` (family: every `M` and `N` of
  level 8's theorem): level 8's theorem as a corollary of
  `ThetaTables.Sound.compactifiedResidualEnergy_le_of_rowChecks`.

## Relations

The checks behind `level8Tables_sound` are level 8's: `trigTableWords612_eq`,
`signedSlot_conversionLiteral150`, `signedSlot_quotientConversionRow150`,
`signedSlot_swirlQuotientRow150`, `signedSlot_identityRow150`, `signedSlot_thetaCosLiteral`,
`signedSlot_thetaSinLiteral` with `storedThetaCosRow_eq` and `storedThetaSinRow_eq`, and
`quarterSinWeight_le_thetaWeight`. The corollary has the statement of level 8's
`compactifiedResidualEnergy_le_of_residualRowChecks` (`Profile/ResidualChain.lean`). It uses
`residualRowCheck_eq_rowCheck`, `rowArray_eq_dataArray`, `packedRows_iff_packedData` and
`residualFactorTable_eq_factorTable` of the general modules.

## What stays open

Level 8 keeps its own proof of its theorem; this module only shows that the general theorem
gives it too. The instance of level 8, its row checks for the refined candidate, is not restated
for the general program.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig CAS.Analysis

/-- Level 8's angular tables as tables of the general program: 150 angular modes, 612 panels,
conversion slots of 840 bits, quotient slots of 856 bits with the bound `2^618`, integer factors
at most `2^17`, the bias `2^272`, and level 8's stored rows. -/
def level8Tables : ThetaTables 150 612 where
  lit := trigTableLiteral612
  wc := 840
  wq := 856
  qb := quotientConversionBound
  cb := 2 ^ 17
  bias := 2 ^ 272
  conv := thetaConvRow
  quot := quotientConversionRow150
  swirl := thetaSwirlRow
  ident := thetaIdentityRow
  cos := storedThetaCosRow
  sin := storedThetaSinRow
  weight := thetaWeight

-- The sizes of the rows are stated with powers such as `2 ^ (352 * 613)`, which the
-- elaborator meets when it checks the terms below; it does not have to evaluate them.
set_option exponentiation.threshold 300000 in
/-- **Level 8's tables are sound**: every field of `ThetaTables.Sound` for `level8Tables` is a
statement of level 8's certificate modules, or one of twelve inequalities between the widths
that the kernel decides. -/
theorem level8Tables_sound : level8Tables.Sound where
  pos := by norm_num
  table := fun k ↦
    (congrArg (fun w : Binary64WordTree (2 * (4 * 612 + 1)) ↦ pairedWordEntry w k)
      trigTableWords612_eq_ofPacked).symm.trans (trigTableWords612_eq k)
  conv_lt := fun _ _ ↦ slot_lt _ _ _
  conv_slot := fun l hl k hk ↦ signedSlot_conversionLiteral150 ⟨l, hl⟩ ⟨k, hk⟩
  quot_lt := fun _ _ ↦ slot_lt _ _ _
  quot_slot := fun l hl _ hs ↦ (signedSlot_quotientConversionRow150 ⟨l, hl⟩ hs).1
  quot_le := fun l hl _ hs ↦ (signedSlot_quotientConversionRow150 ⟨l, hl⟩ hs).2.le
  swirl_lt := fun _ _ ↦ slot_lt _ _ _
  swirl_slot := fun l hl _ ht ↦ signedSlot_swirlQuotientRow150 ⟨l, hl⟩ ht
  ident_lt := fun _ _ ↦ slot_lt _ _ _
  ident_slot := fun l hl _ ht ↦ signedSlot_identityRow150 ⟨l, hl⟩ ht
  cos_lt := fun i _ ↦ (storedThetaCosRow_eq i).trans_lt (slot_lt _ _ _)
  cos_slot := fun i hi n hn ↦
    (congrArg (signedSlot 352 n) (storedThetaCosRow_eq i)).trans
      ((signedSlot_thetaCosLiteral ⟨i, hi⟩ hn).trans
        (congrArg Prod.fst (pairedWordEntry_trigTableWords612 _)))
  sin_lt := fun i _ ↦ (storedThetaSinRow_eq i).trans_lt (slot_lt _ _ _)
  sin_slot := fun i hi n hn ↦
    (congrArg (signedSlot 352 n) (storedThetaSinRow_eq i)).trans
      ((signedSlot_thetaSinLiteral ⟨i, hi⟩ hn).trans
        (congrArg Prod.snd (pairedWordEntry_trigTableWords612 _)))
  weight_le := fun n hn ↦ quarterSinWeight_le_thetaWeight ⟨n, hn⟩
  shift_conv := by cega
  shift_quot := by cega
  fit_conv := by cega
  fit_quot := by cega
  fit_small := by cega
  node_conv := by cega
  node_quot := by cega
  node_small := by cega
  bias_conv := by cega
  bias_quot := by cega
  bias_small := by cega
  factor_le := by cega

/-- The row error of level 8's tables, `151 · 2^17 · 2^63 / 2^244`, is at most level 8's
`2^-156`. -/
theorem level8Tables_rowErr_le : level8Tables.rowErr ≤ 1 / 2 ^ 156 := by
  change ((150 + 1 : ℕ) : ℝ) * (((2 ^ 17 : ℕ) : ℝ) * 2 ^ 63) / 2 ^ 244 ≤ 1 / 2 ^ 156
  norm_num

/-- The parameters of every factor of level 8's program are those of the general program on
`level8Tables`, for every `N`, `M`, literal, data rows, node `j` and factor index `t`. -/
theorem residualFactorSpec_eq_programSpec (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ)
    (j t : ℕ) :
    residualFactorSpec N M lit radRow polRow swRow prRow j t =
      level8Tables.programSpec N M lit radRow polRow swRow prRow j t := rfl

/-- Level 8's factor rows at the node `j` are the factor rows of the general program on
`level8Tables`, for every `N`, `M`, literal and data rows. -/
theorem residualFactorRow_eq_programRow (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ)
    (j : ℕ) :
    residualFactorRow N M lit radRow polRow swRow prRow j =
      level8Tables.programRow N M lit radRow polRow swRow prRow j :=
  funext fun t ↦ (residualFactorRow_def N M lit radRow polRow swRow prRow j t).trans
    ((congrArg (fun s : FactorSpec ↦ factorRow 224 150 s.rows (betaBias M) s.coef s.data
        s.width s.count s.conv s.shift 352 613 (2 ^ 272) s.cp s.cn s.node)
      (residualFactorSpec_eq_programSpec N M lit radRow polRow swRow prRow j t)).trans
      (level8Tables.programRow_def N M lit radRow polRow swRow prRow j t).symm)

/-- Level 8's errors of the node variables are the general ones with the row error `2^-156`. -/
theorem chainErr_eq_chainErrOf (ν νΔ : ℕ → ℝ) :
    chainErr ν νΔ = chainErrOf (1 / 2 ^ 156) ν νΔ := rfl

/-- Level 8's bounds of the node variables are the general ones with the row error `2^-156`. -/
theorem chainBound_eq_chainBoundOf (ν νΔ : ℕ → ℝ) :
    chainBound ν νΔ = chainBoundOf (1 / 2 ^ 156) ν νΔ := rfl

variable {M : ℕ}

/-- **Level 8's theorem from the general one.** The statement is that of level 8's
`compactifiedResidualEnergy_le_of_residualRowChecks`, for every number of radial modes `M` and
`β` panels `N` with `4M + 10 < 2N`: a candidate with 150 angular modes at scale 22, packed data
rows, the stencil test, the norm bounds `ν` and `νΔ`, the perturbation bound `968 δ`, level 8's
row checks at all `β` nodes and the bound `S` of their trapezoid sum give the bound `E` of the
compactified residual energy. The proof is the general theorem
`ThetaTables.Sound.compactifiedResidualEnergy_le_of_rowChecks` at `level8Tables`. -/
theorem level8_compactifiedResidualEnergy_le_of_residualRowChecks
    (B : CandidateCoefficients M 150)
    (hs : B.scale = 22) {N lit : ℕ} (hN : 4 * M + 10 < 2 * N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k) (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (hpol : PackedRows (M + 1) polRow) (hsw : PackedRows M swRow)
    (hpr : PackedRows M prRow) {aR aS aP : Fin M → Fin 150 → ℚ}
    (hR : B.radial = fun m l ↦ (aR m l : ℝ)) (hS : B.swirl = fun m l ↦ (aS m l : ℝ))
    (hP : B.pressure = fun m l ↦ (aP m l : ℝ))
    (hRr : ∀ m l, |(aR m l : ℝ) - (rowArray M radRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hSr : ∀ m l, |(aS m l : ℝ) - (rowArray M swRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hPr : ∀ m l, |(aP m l : ℝ) - (rowArray M prRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hstencil : ∀ m : Fin (M + 1), polarStencilCheck 224 224 M 150 radRow polRow m = true)
    (ν νΔ : ℕ → ℝ)
    (hν : ∀ t < 26, (residualFactorTable (rowArray M radRow) (rowArray (M + 1) polRow)
      (rowArray M swRow) (rowArray M prRow) t).2.2.l1Norm ≤ ν t)
    (hΔ : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin M → Fin 150 → ℚ) (ΔP : Fin (M + 1) → Fin 150 → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔP m l : ℝ)| ≤ (M + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (residualFactorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ νΔ t)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c, pairPolyErr (residualMonomials c) (chainBound ν νΔ) (chainErr ν νΔ) ≤ 968 * δ)
    (bound : ℕ → ℕ)
    (hrow : ∀ j ≤ N, residualRowCheck 352 (betaWord N lit 1 1 j) (betaWord N lit 0 1 j)
      (thetaNodeSin 1) (thetaNodeCos 1) (residualFactorRow N M lit radRow polRow swRow prRow j)
      (bound j) = true)
    {S : ℕ} (hsum : natSum (N + 1) (fun j ↦ trapezoidDouble N j * bound j) ≤ S) {Q E : ℝ}
    (hQ : 3141593 * (S : ℝ) / (4000000 * N * (612 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2)) ≤ Q)
    (hfinal : 4 * Real.pi * (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 ≤ E) :
    B.compactifiedResidualEnergy ≤ ENNReal.ofReal E := by
  have hν' : ∀ t < 26, (factorTable (dataArray 150 M radRow) (dataArray 150 (M + 1) polRow)
      (dataArray 150 M swRow) (dataArray 150 M prRow) t).2.2.l1Norm ≤ ν t := fun t ht ↦ by
    rw [← residualFactorTable_eq_factorTable]
    exact hν t ht
  have hΔ' : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin M → Fin 150 → ℚ) (ΔP : Fin (M + 1) → Fin 150 → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔP m l : ℝ)| ≤ (M + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (factorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ νΔ t := fun t ht ΔR ΔS ΔA ΔP h1 h2 h3 h4 ↦ by
    rw [← residualFactorTable_eq_factorTable]
    exact hΔ t ht ΔR ΔS ΔA ΔP h1 h2 h3 h4
  have hδ' : ∀ c, pairPolyErr (residualMonomials c) (chainBoundOf (1 / 2 ^ 156) ν νΔ)
      (chainErrOf (1 / 2 ^ 156) ν νΔ) ≤ 968 * δ := fun c ↦ by
    rw [← chainBound_eq_chainBoundOf, ← chainErr_eq_chainErrOf]
    exact hδ c
  have hrow' : ∀ j ≤ N, rowCheck 612 level8Tables.weight 352 (betaWord N lit 1 1 j)
      (betaWord N lit 0 1 j) (betaWord 612 level8Tables.lit 1 1)
      (betaWord 612 level8Tables.lit 0 1)
      (level8Tables.programRow N M lit radRow polRow swRow prRow j) (bound j) = true :=
    fun j hj ↦ by
      rw [← residualFactorRow_eq_programRow]
      exact hrow j hj
  exact level8Tables_sound.compactifiedResidualEnergy_le_of_rowChecks B hs hN (by norm_num)
    hlit hwords hM hRb ((packedRows_iff_packedData M radRow).mp hrad)
    ((packedRows_iff_packedData (M + 1) polRow).mp hpol)
    ((packedRows_iff_packedData M swRow).mp hsw) ((packedRows_iff_packedData M prRow).mp hpr)
    hR hS hP hRr hSr hPr hstencil level8Tables_rowErr_le ν νΔ hν' hΔ' hδ0 hδ' bound hrow' hsum
    (by exact_mod_cast hQ) hfinal

end NavierStokes.Nonuniqueness.Exact.Residual
