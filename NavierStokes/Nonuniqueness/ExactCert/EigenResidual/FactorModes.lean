/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddForms
public import NavierStokes.Nonuniqueness.Exact.Odd.SineTables
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Trig

/-!
# The factor tables of the stored odd field with the stored modes

## Motivation

A factor row of the eigenpair residual is close to a separable triple sum of stored slots
(`FactorSpec.approx`). The factor itself is the value of a table: the table of a component of the
stored odd field with operators applied in `β` and in `θ`. Is the triple sum the value of that table
with the stored modes in the place of the cosines and sines?

## The idea

Yes, for each of the 29 factors. A table with replaced modes is linear in the modes, and an operator
on the table acts on the modes: a derivative by `derivModes`, a quotient by the sine by
`divSinModes`, a quotient by the cosine by `divCosModes`. So the value of a factor table is the
value of its base table (radial, polar, swirl or pressure) with transformed modes, a sum over the
radial and angular modes of a data entry, a mode in `β` and an angular part in `θ`. The data entry
is a slot of a data row (`cast_dataArray`), the mode in `β` is a `β` coefficient without its bias
(`betaCoefSinE_sub` and its companions), and the angular part is the inner sum of the row by the
angular forms (`OddTables.Sound.form_radialId` and its companions).

## Main results

All for sound tables `O : OddTables L` and `T : ThetaTables Lp P` with `L ≤ Lp`, every mesh `N` with
its literal, all data rows, every row `j` and every node `n ≤ P` (scope: all); the factors with a
quotient in `β` for `M < 2^14`.

* `approxEval_sineRadialTable`, `approxEval_sinePolarTable`, `approxEval_sineSwirlTable`,
  `approxEval_oddPressureTable`: the base tables.
* `OddTables.Sound.approxEval_eigenFactor_0` to `_28`: the table of each factor with the stored
  modes is `(eigenSpec … t).approx L (betaBiasE M) n`.

## Relations

This is the twin of the second half of the proofs of
`ThetaTables.Sound.abs_approxEval_sub_programRow_0` to `_25` (`ExactCert/Residual/Program.lean`) and
of level 8's `approxEval_radial` and its companions (`Profile/ResidualFactorModes.lean`). The
operator lemmas are `TrigPoly2.approxEval_dβ`, `approxEval_dθ`, `approxEval_divSinβ`,
`approxEval_divSinθ` and `approxEval_divCosβ`. With `FactorSpec.abs_approx_sub_factorRow_le` each
statement gives the distance of a factor row from its table with the stored modes.

## What stays open

The sizes that `FactorSpec.abs_approx_sub_factorRow_le` asks for and the passage from the stored
modes to the exact cosines and sines are not here: they are in `EigenResidual.OddFactorBounds`,
`FactorErrors`, `FactorVars` and `FactorChain`.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-! ### The base tables with replaced modes -/

variable {M L : ℕ}

/-- The radial table of the later columns with replaced modes: the sum over the modes of the
coefficient, the sine of the frequency `2m+2` in `β` and the angular part in `θ`. For all
rational arrays and all modes. -/
theorem approxEval_sineRadialTable (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (Eigenpair.SineTrig.radialTable a).approxEval A B = ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) *
      A 1 (2 * m + 2) *
        ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) * B 0 (2 * j + 1) := by
  simp only [Eigenpair.SineTrig.radialTable, approxEval_sum, approxEval_monomial, eq_ratCast]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The polar table of the later columns with replaced modes. For all rational arrays and all
modes. -/
theorem approxEval_sinePolarTable (a : Fin (M + 1) → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (Eigenpair.SineTrig.polarTable a).approxEval A B =
      ∑ m : Fin (M + 1), ∑ l : Fin L, (a m l : ℝ) * A 1 (2 * m + 2) *
        ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
          ((2 * (j : ℝ) + 1) * B 1 (2 * j + 1)) := by
  simp only [Eigenpair.SineTrig.polarTable, approxEval_sum, approxEval_monomial, eq_ratCast]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The swirl table of the stored odd layout with replaced modes. For all rational arrays and
all modes. -/
theorem approxEval_sineSwirlTable (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (Eigenpair.SineTrig.swirlTable a).approxEval A B =
      ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) * A 1 (2 * m + 2) * B 1 (2 * l + 2) := by
  simp only [Eigenpair.SineTrig.swirlTable, approxEval_sum, approxEval_monomial, eq_ratCast]

/-- The pressure table of the stored odd layout with replaced modes. For all rational arrays
and all modes. -/
theorem approxEval_oddPressureTable (a : Fin M → Fin L → ℚ) (A B : Fin 2 → ℕ → ℝ) :
    (FiniteRank.OddTrig.pressureTable a).approxEval A B =
      ∑ m : Fin M, ∑ l : Fin L, (a m l : ℝ) * A 1 (2 * m + 2) * B 0 (2 * l + 1) := by
  simp only [FiniteRank.OddTrig.pressureTable, approxEval_sum, approxEval_monomial, eq_ratCast]

/-! ### The 29 factors -/

variable {Lp P : ℕ} {T : ThetaTables Lp P} {O : OddTables L}

/-- The table of the factor row `0` of the stored odd field (the node variable `V0`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_0 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (Eigenpair.SineTrig.radialTable (dataArray L M radRow))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 0).approx L (betaBiasE M) n := by
  rw [approxEval_sineRadialTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_radialId hT hL l hn
  simp only at hθ
  have hβ := betaCoefSinE_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 2) =
    ((betaCoefSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `1` of the stored odd field (the node variable `V0b`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_1 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 1).approx L (betaBiasE M) n := by
  rw [approxEval_dβ, approxEval_sineRadialTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_radialId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDCosE_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefDCosE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `2` of the stored odd field (the node variable `V0bb`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_2 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dβ).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 2).approx L (betaBiasE M) n := by
  rw [approxEval_dβ, approxEval_dβ, approxEval_sineRadialTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_radialId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDDSinE_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 2) =
    ((betaCoefDDSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `3` of the stored odd field (the node variable `V0t`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_3 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 3).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_sineRadialTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_radialDθ hT hL l hn
  simp only at hθ
  have hβ := betaCoefSinE_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 2) =
    ((betaCoefSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `4` of the stored odd field (the node variable `Q0`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_4 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 4).approx L (betaBiasE M) n := by
  rw [approxEval_divSinβ, approxEval_sineRadialTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_radialId hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `5` of the stored odd field (the node variable `Q0t`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_5 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 5).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_divSinβ, approxEval_sineRadialTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_radialDθ hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `6` of the stored odd field (the node variable `Z`), with the stored
modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_6 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 6).approx L (betaBiasE M) n := by
  rw [approxEval_divSinθ, approxEval_dθ, approxEval_divSinβ, approxEval_sineRadialTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_radialQ hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `7` of the stored odd field (the node variable `Zt`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_7 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 7).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_divSinθ, approxEval_dθ, approxEval_divSinβ,
    approxEval_sineRadialTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_radialDθQ hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `8` of the stored odd field (the node variable `V1`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_8 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 8).approx L (betaBiasE M) n := by
  rw [approxEval_sinePolarTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_polarId hT hL l hn
  simp only at hθ
  have hβ := betaCoefSinE_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 2) =
    ((betaCoefSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `9` of the stored odd field (the node variable `V1b`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_9 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 9).approx L (betaBiasE M) n := by
  rw [approxEval_dβ, approxEval_sinePolarTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_polarId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDCosE_sub (N := N) (lit := lit) (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefDCosE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `10` of the stored odd field (the node variable `V1bb`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_10 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dβ).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 10).approx L (betaBiasE M) n := by
  rw [approxEval_dβ, approxEval_dβ, approxEval_sinePolarTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_polarId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDDSinE_sub (N := N) (lit := lit) (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 2) =
    ((betaCoefDDSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `11` of the stored odd field (the node variable `V1t`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_11 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 11).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_sinePolarTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_polarDθ hT hL l hn
  simp only at hθ
  have hβ := betaCoefSinE_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 2) =
    ((betaCoefSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `12` of the stored odd field (the node variable `W1`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_12 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow))))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 12).approx L (betaBiasE M) n := by
  rw [approxEval_divSinθ, approxEval_divSinβ, approxEval_sinePolarTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_polarQ hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `13` of the stored odd field (the node variable `W1t`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_13 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 13).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_divSinθ, approxEval_divSinβ, approxEval_sinePolarTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_polarDθQ hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `14` of the stored odd field (the node variable `W1tt`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_14 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))).dθ).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 14).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_dθ, approxEval_divSinθ, approxEval_divSinβ,
    approxEval_sinePolarTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_polarDθDθQ hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `15` of the stored odd field (the node variable `V2`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_15 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (Eigenpair.SineTrig.swirlTable (dataArray L M swRow))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 15).approx L (betaBiasE M) n := by
  rw [approxEval_sineSwirlTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_swirlId hT hL l hn
  simp only at hθ
  have hβ := betaCoefSinE_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 2) =
    ((betaCoefSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `16` of the stored odd field (the node variable `V2b`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_16 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 16).approx L (betaBiasE M) n := by
  rw [approxEval_dβ, approxEval_sineSwirlTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_swirlId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDCosE_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefDCosE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `17` of the stored odd field (the node variable `V2bb`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_17 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dβ).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 17).approx L (betaBiasE M) n := by
  rw [approxEval_dβ, approxEval_dβ, approxEval_sineSwirlTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_swirlId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDDSinE_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 2) =
    ((betaCoefDDSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `18` of the stored odd field (the node variable `V2t`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_18 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 18).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_sineSwirlTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_swirlDθ hT hL l hn
  simp only at hθ
  have hβ := betaCoefSinE_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 2) =
    ((betaCoefSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `19` of the stored odd field (the node variable `V2q`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_19 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (divSinθ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 19).approx L (betaBiasE M) n := by
  rw [approxEval_divSinθ, approxEval_sineSwirlTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_swirlQ hT hL l hn
  simp only at hθ
  have hβ := betaCoefSinE_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 2) =
    ((betaCoefSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `20` of the stored odd field (the node variable `W2`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_20 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow))))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 20).approx L (betaBiasE M) n := by
  rw [approxEval_divSinθ, approxEval_divSinβ, approxEval_sineSwirlTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_swirlQ hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `21` of the stored odd field (the node variable `W2t`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_21 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 21).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_divSinθ, approxEval_divSinβ, approxEval_sineSwirlTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_swirlDθQ hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `22` of the stored odd field (the node variable `W2tt`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_22 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))).dθ).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 22).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_dθ, approxEval_divSinθ, approxEval_divSinβ,
    approxEval_sineSwirlTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_swirlDθDθQ hT hL l hn
  simp only at hθ
  have hβ := betaCoefQE_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefQE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `23` of the stored odd field (the node variable `D0`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_23 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (divCosβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 23).approx L (betaBiasE M) n := by
  rw [approxEval_divCosβ, approxEval_sineRadialTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_radialId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDE_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divCosModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefDE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `24` of the stored odd field (the node variable `D1`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_24 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (divCosβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 24).approx L (betaBiasE M) n := by
  rw [approxEval_divCosβ, approxEval_sinePolarTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_polarId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDE_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show divCosModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefDE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `25` of the stored odd field (the node variable `D2`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_25 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} (hM : M < 2 ^ 14) {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (divCosβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 25).approx L (betaBiasE M) n := by
  rw [approxEval_divCosβ, approxEval_sineSwirlTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_swirlId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDE_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divCosModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefDE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `26` of the stored odd field (the node variable `P`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_26 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        (FiniteRank.OddTrig.pressureTable (dataArray L M prRow))
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 26).approx L (betaBiasE M) n := by
  rw [approxEval_oddPressureTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_pressureId hT hL l hn
  simp only at hθ
  have hβ := betaCoefSinE_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 2) =
    ((betaCoefSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `27` of the stored odd field (the node variable `Pb`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_27 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((FiniteRank.OddTrig.pressureTable (dataArray L M prRow)).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 27).approx L (betaBiasE M) n := by
  rw [approxEval_dβ, approxEval_oddPressureTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_pressureId hT hL l hn
  simp only at hθ
  have hβ := betaCoefDCosE_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 2) =
    ((betaCoefDCosE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The table of the factor row `28` of the stored odd field (the node variable `Pt`), with the
stored modes, is the triple sum of its row, for sound tables, every mesh and all data rows. -/
theorem OddTables.Sound.approxEval_eigenFactor_28 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {N M lit : ℕ} {radRow polRow swRow prRow : ℕ → ℕ} (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    approxEval
        ((FiniteRank.OddTrig.pressureTable (dataArray L M prRow)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) =
      (eigenSpec T O N M lit radRow polRow swRow prRow j 28).approx L (betaBiasE M) n := by
  rw [approxEval_dθ, approxEval_oddPressureTable]
  simp only [FactorSpec.approx, eigenSpec]
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hO.form_pressureDθ hT hL l hn
  simp only at hθ
  have hβ := betaCoefSinE_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 2) =
    ((betaCoefSinE N M lit j m : ℝ) - betaBiasE M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

end NavierStokes.Nonuniqueness.Exact.EigenResidual
