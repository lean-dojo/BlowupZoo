/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FactorModes
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddFactorBounds
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.BetaBounds

/-!
# The factor rows of the stored odd field against their tables with the stored modes

## Motivation

The row program computes each of the 29 factors of the stored odd field at a node by a packed factor
row. How far is a slot of the row from the value of the table of the factor with the stored modes in
the place of the cosines and sines?

## The idea

At most `T.rowErr`, the row error of the tables of the profile. The table with the stored modes is
the triple sum of the row (`OddTables.Sound.approxEval_eigenFactor_0` to `_28`), and the row is
within `T.rowErr` of its triple sum when the three stages fit
(`OddTables.Sound.abs_sub_factorRow_conv_le` and its three companions). The data slots are at most
`2^125` for packed data, the `β` coefficients without their bias are at most `(2M+3)^2 2^63`, and
the integer factors are at most `T.cb`.

## Main results

All for sound tables `O : OddTables L` and `T : ThetaTables Lp P` with `L ≤ Lp` and
`O.Fits T Kc Kq`, every mesh `N` with its literal, every `M` with `(M + 1) (2M + 3)^2 2^63 < 2^98`,
packed data rows, every row `j` and every node `n ≤ P` (scope: all); the factors with a quotient in
`β` for `M < 2^14`.

* `eigenRow_0` to `eigenRow_28`: each factor row as a `factorRow`.
* `OddTables.Sound.abs_approxEval_sub_eigenRow_0` to `_28`: the 29 error bounds.

## Relations

This is the twin of `ThetaTables.Sound.abs_approxEval_sub_programRow_0` to `_25`
(`ExactCert/Residual/Program.lean`). The sizes of the `β` coefficients are
`natAbs_betaCoefSinE_sub_le` and its companions (`EigenResidual.BetaBounds`). For the tables of the
certificate the hypotheses are `oddTables_sound`, `tables_sound` and `oddTables_fits`.

## What stays open

The passage from the stored modes to the exact cosines and sines, and from the data rows to the
coefficients of the stored odd field, is not here: it is in `EigenResidual.FactorVars`,
`ExactTables` and `FactorChain`.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

variable {Lp L P : ℕ} {T : ThetaTables Lp P} {O : OddTables L}

/-! ### The factor rows as packed sums -/

/-- The factor row `0` of the stored odd field (the node variable `V0`) as a packed sum in three
stages. -/
theorem eigenRow_0 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 0 =
      factorRow 224 L M (betaBiasE M) (betaCoefSinE N M lit j) radRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `1` of the stored odd field (the node variable `V0b`) as a packed sum in three
stages. -/
theorem eigenRow_1 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 1 =
      factorRow 224 L M (betaBiasE M) (betaCoefDCosE N M lit j) radRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `2` of the stored odd field (the node variable `V0bb`) as a packed sum in three
stages. -/
theorem eigenRow_2 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 2 =
      factorRow 224 L M (betaBiasE M) (betaCoefDDSinE N M lit j) radRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `3` of the stored odd field (the node variable `V0t`) as a packed sum in three
stages. -/
theorem eigenRow_3 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 3 =
      factorRow 224 L M (betaBiasE M) (betaCoefSinE N M lit j) radRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k + 1)
        (fun k ↦ T.sin (2 * k + 1)) := rfl

/-- The factor row `4` of the stored odd field (the node variable `Q0`) as a packed sum in three
stages. -/
theorem eigenRow_4 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 4 =
      factorRow 224 L M (betaBiasE M) (betaCoefQE N M lit j) radRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `5` of the stored odd field (the node variable `Q0t`) as a packed sum in three
stages. -/
theorem eigenRow_5 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 5 =
      factorRow 224 L M (betaBiasE M) (betaCoefQE N M lit j) radRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k + 1)
        (fun k ↦ T.sin (2 * k + 1)) := rfl

/-- The factor row `6` of the stored odd field (the node variable `Z`) as a packed sum in three
stages. -/
theorem eigenRow_6 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 6 =
      factorRow 224 L M (betaBiasE M) (betaCoefQE N M lit j) radRow O.wq L
        O.quot (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun _ ↦ 1)
        (fun k ↦ T.cos (2 * k)) := rfl

/-- The factor row `7` of the stored odd field (the node variable `Zt`) as a packed sum in three
stages. -/
theorem eigenRow_7 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 7 =
      factorRow 224 L M (betaBiasE M) (betaCoefQE N M lit j) radRow O.wq L
        O.quot (4 * L) 352 (P + 1) T.bias (fun k ↦ 2 * k) (fun _ ↦ 0)
        (fun k ↦ T.sin (2 * k)) := rfl

/-- The factor row `8` of the stored odd field (the node variable `V1`) as a packed sum in three
stages. -/
theorem eigenRow_8 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 8 =
      factorRow 224 L (M + 1) (betaBiasE M) (betaCoefSinE N M lit j) polRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun k ↦ 2 * k + 1) (fun _ ↦ 0)
        (fun k ↦ T.sin (2 * k + 1)) := rfl

/-- The factor row `9` of the stored odd field (the node variable `V1b`) as a packed sum in three
stages. -/
theorem eigenRow_9 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 9 =
      factorRow 224 L (M + 1) (betaBiasE M) (betaCoefDCosE N M lit j) polRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun k ↦ 2 * k + 1) (fun _ ↦ 0)
        (fun k ↦ T.sin (2 * k + 1)) := rfl

/-- The factor row `10` of the stored odd field (the node variable `V1bb`) as a packed sum in three
stages. -/
theorem eigenRow_10 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 10 =
      factorRow 224 L (M + 1) (betaBiasE M) (betaCoefDDSinE N M lit j) polRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun k ↦ 2 * k + 1) (fun _ ↦ 0)
        (fun k ↦ T.sin (2 * k + 1)) := rfl

/-- The factor row `11` of the stored odd field (the node variable `V1t`) as a packed sum in three
stages. -/
theorem eigenRow_11 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 11 =
      factorRow 224 L (M + 1) (betaBiasE M) (betaCoefSinE N M lit j) polRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun k ↦ (2 * k + 1) ^ 2) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `12` of the stored odd field (the node variable `W1`) as a packed sum in three
stages. -/
theorem eigenRow_12 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 12 =
      factorRow 224 L (M + 1) (betaBiasE M) (betaCoefQE N M lit j) polRow O.wq L
        O.quot (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k)) := rfl

/-- The factor row `13` of the stored odd field (the node variable `W1t`) as a packed sum in three
stages. -/
theorem eigenRow_13 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 13 =
      factorRow 224 L (M + 1) (betaBiasE M) (betaCoefQE N M lit j) polRow O.wq L
        O.quot (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k)
        (fun k ↦ T.sin (2 * k)) := rfl

/-- The factor row `14` of the stored odd field (the node variable `W1tt`) as a packed sum in three
stages. -/
theorem eigenRow_14 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 14 =
      factorRow 224 L (M + 1) (betaBiasE M) (betaCoefQE N M lit j) polRow O.wq L
        O.quot (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 4 * k ^ 2)
        (fun k ↦ T.cos (2 * k)) := rfl

/-- The factor row `15` of the stored odd field (the node variable `V2`) as a packed sum in three
stages. -/
theorem eigenRow_15 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 15 =
      factorRow 224 L M (betaBiasE M) (betaCoefSinE N M lit j) swRow 240 L
        O.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.sin (2 * k + 2)) := rfl

/-- The factor row `16` of the stored odd field (the node variable `V2b`) as a packed sum in three
stages. -/
theorem eigenRow_16 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 16 =
      factorRow 224 L M (betaBiasE M) (betaCoefDCosE N M lit j) swRow 240 L
        O.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.sin (2 * k + 2)) := rfl

/-- The factor row `17` of the stored odd field (the node variable `V2bb`) as a packed sum in three
stages. -/
theorem eigenRow_17 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 17 =
      factorRow 224 L M (betaBiasE M) (betaCoefDDSinE N M lit j) swRow 240 L
        O.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.sin (2 * k + 2)) := rfl

/-- The factor row `18` of the stored odd field (the node variable `V2t`) as a packed sum in three
stages. -/
theorem eigenRow_18 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 18 =
      factorRow 224 L M (betaBiasE M) (betaCoefSinE N M lit j) swRow 240 L
        O.ident 0 352 (P + 1) T.bias (fun k ↦ 2 * k + 2) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 2)) := rfl

/-- The factor row `19` of the stored odd field (the node variable `V2q`) as a packed sum in three
stages. -/
theorem eigenRow_19 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 19 =
      factorRow 224 L M (betaBiasE M) (betaCoefSinE N M lit j) swRow 240 L
        O.swirl 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `20` of the stored odd field (the node variable `W2`) as a packed sum in three
stages. -/
theorem eigenRow_20 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 20 =
      factorRow 224 L M (betaBiasE M) (betaCoefQE N M lit j) swRow 240 L
        O.swirl 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `21` of the stored odd field (the node variable `W2t`) as a packed sum in three
stages. -/
theorem eigenRow_21 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 21 =
      factorRow 224 L M (betaBiasE M) (betaCoefQE N M lit j) swRow 240 L
        O.swirl 0 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k + 1)
        (fun k ↦ T.sin (2 * k + 1)) := rfl

/-- The factor row `22` of the stored odd field (the node variable `W2tt`) as a packed sum in three
stages. -/
theorem eigenRow_22 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 22 =
      factorRow 224 L M (betaBiasE M) (betaCoefQE N M lit j) swRow 240 L
        O.swirl 0 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ (2 * k + 1) ^ 2)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `23` of the stored odd field (the node variable `D0`) as a packed sum in three
stages. -/
theorem eigenRow_23 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 23 =
      factorRow 224 L M (betaBiasE M) (betaCoefDE N M lit j) radRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `24` of the stored odd field (the node variable `D1`) as a packed sum in three
stages. -/
theorem eigenRow_24 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 24 =
      factorRow 224 L (M + 1) (betaBiasE M) (betaCoefDE N M lit j) polRow O.wc L
        O.conv (4 * L) 352 (P + 1) T.bias (fun k ↦ 2 * k + 1) (fun _ ↦ 0)
        (fun k ↦ T.sin (2 * k + 1)) := rfl

/-- The factor row `25` of the stored odd field (the node variable `D2`) as a packed sum in three
stages. -/
theorem eigenRow_25 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 25 =
      factorRow 224 L M (betaBiasE M) (betaCoefDE N M lit j) swRow 240 L
        O.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.sin (2 * k + 2)) := rfl

/-- The factor row `26` of the stored odd field (the node variable `P`) as a packed sum in three
stages. -/
theorem eigenRow_26 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 26 =
      factorRow 224 L M (betaBiasE M) (betaCoefSinE N M lit j) prRow 240 L
        O.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `27` of the stored odd field (the node variable `Pb`) as a packed sum in three
stages. -/
theorem eigenRow_27 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 27 =
      factorRow 224 L M (betaBiasE M) (betaCoefDCosE N M lit j) prRow 240 L
        O.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
        (fun k ↦ T.cos (2 * k + 1)) := rfl

/-- The factor row `28` of the stored odd field (the node variable `Pt`) as a packed sum in three
stages. -/
theorem eigenRow_28 (T : ThetaTables Lp P) (O : OddTables L) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    eigenRow T O N M lit radRow polRow swRow prRow j 28 =
      factorRow 224 L M (betaBiasE M) (betaCoefSinE N M lit j) prRow 240 L
        O.ident 0 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k + 1)
        (fun k ↦ T.sin (2 * k + 1)) := rfl

/-! ### The 29 error bounds -/

/-- The packed row of the factor `0` of the stored odd field (the node variable `V0`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_0 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (Eigenpair.SineTrig.radialTable (dataArray L M radRow))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 0) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_0]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m _ ↦ natAbs_betaCoefSinE_sub_le m j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_0 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `1` of the stored odd field (the node variable `V0b`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_1 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 1) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_1]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefDCosE_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_1 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `2` of the stored odd field (the node variable `V0bb`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_2 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dβ).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 2) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_2]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefDDSinE_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_2 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `3` of the stored odd field (the node variable `V0t`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_3 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((Eigenpair.SineTrig.radialTable (dataArray L M radRow)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 3) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_3]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m _ ↦ natAbs_betaCoefSinE_sub_le m j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  exact hO.approxEval_eigenFactor_3 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `4` of the stored odd field (the node variable `Q0`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_4 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 4) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_4]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_4 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `5` of the stored odd field (the node variable `Q0t`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_5 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 5) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_5]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  exact hO.approxEval_eigenFactor_5 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `6` of the stored odd field (the node variable `Z`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_6 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 6) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_6]
  refine hO.abs_sub_factorRow_quot_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) hT.one_le_cb)
  exact hO.approxEval_eigenFactor_6 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `7` of the stored odd field (the node variable `Zt`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_7 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow))).dθ)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 7) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_7]
  refine hO.abs_sub_factorRow_quot_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_7 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `8` of the stored odd field (the node variable `V1`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_8 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 8) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_8]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m _ ↦ natAbs_betaCoefSinE_sub_le m j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_8 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `9` of the stored odd field (the node variable `V1b`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_9 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 9) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_9]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefDCosE_sub_le (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_9 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `10` of the stored odd field (the node variable `V1bb`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_10 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dβ).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 10) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_10]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefDDSinE_sub_le (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_10 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `11` of the stored odd field (the node variable `V1t`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_11 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 11) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_11]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m _ ↦ natAbs_betaCoefSinE_sub_le m j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.sq_le_cb (by omega)) (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_11 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `12` of the stored odd field (the node variable `W1`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_12 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow))))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 12) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_12]
  refine hO.abs_sub_factorRow_quot_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_12 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `13` of the stored odd field (the node variable `W1t`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_13 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 13) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_13]
  refine hO.abs_sub_factorRow_quot_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  exact hO.approxEval_eigenFactor_13 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `14` of the stored odd field (the node variable `W1tt`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_14 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))).dθ).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 14) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_14]
  refine hO.abs_sub_factorRow_quot_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.four_mul_sq_le_cb (by omega)))
  exact hO.approxEval_eigenFactor_14 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `15` of the stored odd field (the node variable `V2`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_15 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (Eigenpair.SineTrig.swirlTable (dataArray L M swRow))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 15) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_15]
  refine hO.abs_sub_factorRow_ident_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m _ ↦ natAbs_betaCoefSinE_sub_le m j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_15 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `16` of the stored odd field (the node variable `V2b`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_16 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 16) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_16]
  refine hO.abs_sub_factorRow_ident_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefDCosE_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_16 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `17` of the stored odd field (the node variable `V2bb`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_17 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dβ).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 17) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_17]
  refine hO.abs_sub_factorRow_ident_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefDDSinE_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_17 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `18` of the stored odd field (the node variable `V2t`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_18 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((Eigenpair.SineTrig.swirlTable (dataArray L M swRow)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 18) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_18]
  refine hO.abs_sub_factorRow_ident_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m _ ↦ natAbs_betaCoefSinE_sub_le m j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_18 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `19` of the stored odd field (the node variable `V2q`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_19 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (divSinθ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 19) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_19]
  refine hO.abs_sub_factorRow_swirl_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m _ ↦ natAbs_betaCoefSinE_sub_le m j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_19 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `20` of the stored odd field (the node variable `W2`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_20 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow))))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 20) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_20]
  refine hO.abs_sub_factorRow_swirl_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_20 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `21` of the stored odd field (the node variable `W2t`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_21 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 21) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_21]
  refine hO.abs_sub_factorRow_swirl_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  exact hO.approxEval_eigenFactor_21 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `22` of the stored odd field (the node variable `W2tt`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_22 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))).dθ).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 22) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_22]
  refine hO.abs_sub_factorRow_swirl_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefQE_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.sq_le_cb (by omega)))
  exact hO.approxEval_eigenFactor_22 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `23` of the stored odd field (the node variable `D0`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_23 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (divCosβ (Eigenpair.SineTrig.radialTable (dataArray L M radRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 23) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_23]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefDE_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_23 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `24` of the stored odd field (the node variable `D1`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_24 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (divCosβ (Eigenpair.SineTrig.polarTable (dataArray L (M + 1) polRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 24) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_24]
  refine hO.abs_sub_factorRow_conv_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefDE_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_24 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `25` of the stored odd field (the node variable `D2`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_25 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (divCosβ (Eigenpair.SineTrig.swirlTable (dataArray L M swRow)))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 25) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_25]
  refine hO.abs_sub_factorRow_ident_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefDE_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_25 hT hL hM (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `26` of the stored odd field (the node variable `P`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_26 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        (FiniteRank.OddTrig.pressureTable (dataArray L M prRow))
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 26) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_26]
  refine hO.abs_sub_factorRow_ident_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpr.1 hpr.2
    (fun m _ ↦ natAbs_betaCoefSinE_sub_le m j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_26 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `27` of the stored odd field (the node variable `Pb`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_27 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((FiniteRank.OddTrig.pressureTable (dataArray L M prRow)).dβ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 27) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_27]
  refine hO.abs_sub_factorRow_ident_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpr.1 hpr.2
    (fun m hm ↦ natAbs_betaCoefDCosE_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  exact hO.approxEval_eigenFactor_27 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

/-- The packed row of the factor `28` of the stored odd field (the node variable `Pt`) is within
`T.rowErr` of its table with the stored modes, for sound tables, every mesh and packed data. -/
theorem OddTables.Sound.abs_approxEval_sub_eigenRow_28 (hO : O.Sound) (hT : T.Sound)
    (hL : L ≤ Lp) {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 3) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |approxEval
        ((FiniteRank.OddTrig.pressureTable (dataArray L M prRow)).dθ)
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (eigenRow T O N M lit radRow polRow swRow prRow j 28) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [eigenRow_28]
  refine hO.abs_sub_factorRow_ident_le hT hL hF (Rb := (2 * M + 3) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpr.1 hpr.2
    (fun m _ ↦ natAbs_betaCoefSinE_sub_le m j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  exact hO.approxEval_eigenFactor_28 hT hL (radRow := radRow) (polRow := polRow)
    (swRow := swRow) (prRow := prRow) j hn

end NavierStokes.Nonuniqueness.Exact.EigenResidual
