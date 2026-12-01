/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Program
public import NavierStokes.Nonuniqueness.Profile.ResidualFactorTables

/-!
# The factor tables of the residual as one family, for every number of angular modes

## Motivation

The node formula of the residual has 26 factors. The chain from the row checks to the energy treats
them together. Which properties of the whole family does it need, and do they hold for `L` angular
modes?

## The idea

`factorTable` is the family of the 26 factor tables of rational coefficient arrays of the radial,
polar, swirl and pressure components, each with its own degrees. Three statements hold for all 26.
The packed factor rows of the program are within `T.rowErr` of the tables with the stored modes
(`ThetaTables.Sound.abs_approxEval_factorTable_sub_le`). The factor values of a candidate with these
arrays are the evaluations of the tables, with the overwritten polar array
(`exactNodeVars_eq_factorTable`). Changing the arrays changes each factor by at most the `ℓ¹` norm
of the factor table of the changes (`abs_eval_factorTable_add_sub_le`). Each is proved one factor at
a time.

## Main results

All for every `M` and `L` (scope: all); the first also for every `P` and sound tables.

* `factorTable`: the family.
* `ThetaTables.Sound.abs_approxEval_factorTable_sub_le`: the error of the program.
* `exactNodeVars_eq_factorTable`: the factor values of a candidate.
* `abs_eval_factorTable_add_sub_le`: the change of a factor.

## Relations

This is the general form of level 8's `residualFactorTable`,
`abs_approxEval_residualFactorTable_sub_le`, `exactNodeVars_eq_residualFactorTable` and
`abs_eval_residualFactorTable_add_sub_le` (`Profile/ResidualFactorTables.lean`), which fix 150
angular modes by the type of the arrays; the link is `residualFactorTable_eq_factorTable`. The
additivity lemmas `radialTable_add`, `polarTable_add`, `swirlTable_add` and `pressureTable_add` are
level 8's. `Residual.NormSums` bounds the norms and `Residual.Chain` uses the three statements.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

variable {M L P : ℕ} {T : ThetaTables L P}

/-- The 26 factor tables of rational arrays with `L` angular modes in the order of the node
formula, with their degrees: radial `aR`, polar `bP`, swirl `aS` and pressure `aP`. -/
noncomputable def factorTable (aR : Fin M → Fin L → ℚ) (bP : Fin (M + 1) → Fin L → ℚ)
    (aS aP : Fin M → Fin L → ℚ) (t : ℕ) : Σ Mβ Mθ : ℕ, TrigPoly2 Mβ Mθ ℚ :=
  match t with
  | 0 => ⟨_, _, (radialTable aR)⟩
  | 1 => ⟨_, _, ((radialTable aR).dβ)⟩
  | 2 => ⟨_, _, ((radialTable aR).dβ.dβ)⟩
  | 3 => ⟨_, _, ((radialTable aR).dθ)⟩
  | 4 => ⟨_, _, (divSinβ (radialTable aR))⟩
  | 5 => ⟨_, _, ((divSinβ (radialTable aR)).dθ)⟩
  | 6 => ⟨_, _, (divSinθ (divSinβ (radialTable aR)).dθ)⟩
  | 7 => ⟨_, _, ((divSinθ (divSinβ (radialTable aR)).dθ).dθ)⟩
  | 8 => ⟨_, _, (polarTable bP)⟩
  | 9 => ⟨_, _, ((polarTable bP).dβ)⟩
  | 10 => ⟨_, _, ((polarTable bP).dβ.dβ)⟩
  | 11 => ⟨_, _, ((polarTable bP).dθ)⟩
  | 12 => ⟨_, _, (divSinθ (divSinβ (polarTable bP)))⟩
  | 13 => ⟨_, _, ((divSinθ (divSinβ (polarTable bP))).dθ)⟩
  | 14 => ⟨_, _, ((divSinθ (divSinβ (polarTable bP))).dθ.dθ)⟩
  | 15 => ⟨_, _, (swirlTable aS)⟩
  | 16 => ⟨_, _, ((swirlTable aS).dβ)⟩
  | 17 => ⟨_, _, ((swirlTable aS).dβ.dβ)⟩
  | 18 => ⟨_, _, ((swirlTable aS).dθ)⟩
  | 19 => ⟨_, _, (divSinθ (swirlTable aS))⟩
  | 20 => ⟨_, _, (divSinθ (divSinβ (swirlTable aS)))⟩
  | 21 => ⟨_, _, ((divSinθ (divSinβ (swirlTable aS))).dθ)⟩
  | 22 => ⟨_, _, ((divSinθ (divSinβ (swirlTable aS))).dθ.dθ)⟩
  | 23 => ⟨_, _, (pressureTable aP)⟩
  | 24 => ⟨_, _, ((pressureTable aP).dβ)⟩
  | 25 => ⟨_, _, ((pressureTable aP).dθ)⟩
  | _ => ⟨0, 0, 0⟩

/-- Level 8's family of factor tables is the case of 150 angular modes. -/
theorem residualFactorTable_eq_factorTable (aR : Fin M → Fin 150 → ℚ)
    (bP : Fin (M + 1) → Fin 150 → ℚ) (aS aP : Fin M → Fin 150 → ℚ) (t : ℕ) :
    residualFactorTable aR bP aS aP t = factorTable aR bP aS aP t := rfl

/-- Every packed factor row of the program is within `T.rowErr` of its table with the stored
modes, for sound tables with `L` modes and `P` panels and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_factorTable_sub_le (hT : T.Sound) {N lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow)
    (hpol : PackedData L (M + 1) polRow) (hsw : PackedData L M swRow)
    (hpr : PackedData L M prRow) (j : ℕ) {n : ℕ} (hn : n < P + 1) {t : ℕ} (ht : t < 26) :
    |(factorTable (dataArray L M radRow) (dataArray L (M + 1) polRow) (dataArray L M swRow)
        (dataArray L M prRow) t).2.2.approxEval (betaModesOf N lit j)
        (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j t) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  interval_cases t
  · exact hT.abs_approxEval_sub_programRow_0 hRb hrad j hn
  · exact hT.abs_approxEval_sub_programRow_1 hRb hrad j hn
  · exact hT.abs_approxEval_sub_programRow_2 hRb hrad j hn
  · exact hT.abs_approxEval_sub_programRow_3 hRb hrad j hn
  · exact hT.abs_approxEval_sub_programRow_4 hM hRb hrad j hn
  · exact hT.abs_approxEval_sub_programRow_5 hM hRb hrad j hn
  · exact hT.abs_approxEval_sub_programRow_6 hM hRb hrad j hn
  · exact hT.abs_approxEval_sub_programRow_7 hM hRb hrad j hn
  · exact hT.abs_approxEval_sub_programRow_8 hRb hpol j hn
  · exact hT.abs_approxEval_sub_programRow_9 hRb hpol j hn
  · exact hT.abs_approxEval_sub_programRow_10 hRb hpol j hn
  · exact hT.abs_approxEval_sub_programRow_11 hRb hpol j hn
  · exact hT.abs_approxEval_sub_programRow_12 hM hRb hpol j hn
  · exact hT.abs_approxEval_sub_programRow_13 hM hRb hpol j hn
  · exact hT.abs_approxEval_sub_programRow_14 hM hRb hpol j hn
  · exact hT.abs_approxEval_sub_programRow_15 hRb hsw j hn
  · exact hT.abs_approxEval_sub_programRow_16 hRb hsw j hn
  · exact hT.abs_approxEval_sub_programRow_17 hRb hsw j hn
  · exact hT.abs_approxEval_sub_programRow_18 hRb hsw j hn
  · exact hT.abs_approxEval_sub_programRow_19 hRb hsw j hn
  · exact hT.abs_approxEval_sub_programRow_20 hM hRb hsw j hn
  · exact hT.abs_approxEval_sub_programRow_21 hM hRb hsw j hn
  · exact hT.abs_approxEval_sub_programRow_22 hRb hsw j hn
  · exact hT.abs_approxEval_sub_programRow_23 hRb hpr j hn
  · exact hT.abs_approxEval_sub_programRow_24 hRb hpr j hn
  · exact hT.abs_approxEval_sub_programRow_25 hRb hpr j hn

/-- The factor values of a candidate with `L` angular modes and rational arrays are the
evaluations of the factor tables, with the overwritten polar array. -/
theorem exactNodeVars_eq_factorTable (B : CandidateCoefficients M L)
    {aR aS aP : Fin M → Fin L → ℚ} (hR : B.radial = fun m l ↦ (aR m l : ℝ))
    (hS : B.swirl = fun m l ↦ (aS m l : ℝ)) (hP : B.pressure = fun m l ↦ (aP m l : ℝ))
    (β θ : ℝ) {t : ℕ} (ht : t < 26) :
    exactNodeVars B β θ (t + 4) =
      (factorTable aR (polarOverwrite aR) aS aP t).2.2.eval β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 : B.velocityTrig 0 = (radialTable aR).map (algebraMap ℚ ℝ) := by
    rw [map_radialTable]
    simp only [eq_ratCast, CandidateCoefficients.velocityTrig, CandidateCoefficients.radialTrig,
      hR, Matrix.cons_val_zero]
  have h1 : B.velocityTrig 1 = (polarTable (polarOverwrite aR)).map (algebraMap ℚ ℝ) := by
    rw [map_polarTable]
    simp only [map_polarOverwrite]
    simp only [eq_ratCast, CandidateCoefficients.velocityTrig, CandidateCoefficients.polarTrig,
      CandidateCoefficients.overwrittenPolar_eq, hR, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h2 : B.velocityTrig 2 = (swirlTable aS).map (algebraMap ℚ ℝ) := by
    rw [map_swirlTable]
    simp only [eq_ratCast, CandidateCoefficients.velocityTrig, CandidateCoefficients.swirlTrig,
      hS, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hp : B.pressureTrig = (pressureTable aP).map (algebraMap ℚ ℝ) := by
    rw [map_pressureTable]
    simp only [eq_ratCast, CandidateCoefficients.pressureTrig, hP]
  interval_cases t
  · change (B.velocityTrig 0).eval β θ =
      (radialTable aR).eval β θ
    simp only [h0]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 0).dβ.eval β θ =
      ((radialTable aR).dβ).eval β θ
    simp only [h0, ← map_dβ]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 0).dβ.dβ.eval β θ =
      ((radialTable aR).dβ.dβ).eval β θ
    simp only [h0, ← map_dβ]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 0).dθ.eval β θ =
      ((radialTable aR).dθ).eval β θ
    simp only [h0, ← map_dθ]
    exact eval_map _ hf _ _ _
  · change (divSinβ (B.velocityTrig 0)).eval β θ =
      (divSinβ (radialTable aR)).eval β θ
    simp only [h0, ← map_divSinβ]
    exact eval_map _ hf _ _ _
  · change (divSinβ (B.velocityTrig 0)).dθ.eval β θ =
      ((divSinβ (radialTable aR)).dθ).eval β θ
    simp only [h0, ← map_dθ, ← map_divSinβ]
    exact eval_map _ hf _ _ _
  · change (radialDθDivSinβθ B.velocityTrig).eval β θ =
      (divSinθ (divSinβ (radialTable aR)).dθ).eval β θ
    simp only [radialDθDivSinβθ, h0, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
    exact eval_map _ hf _ _ _
  · change (radialDθDivSinβθ B.velocityTrig).dθ.eval β θ =
      ((divSinθ (divSinβ (radialTable aR)).dθ).dθ).eval β θ
    simp only [radialDθDivSinβθ, h0, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 1).eval β θ =
      (polarTable (polarOverwrite aR)).eval β θ
    simp only [h1]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 1).dβ.eval β θ =
      ((polarTable (polarOverwrite aR)).dβ).eval β θ
    simp only [h1, ← map_dβ]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 1).dβ.dβ.eval β θ =
      ((polarTable (polarOverwrite aR)).dβ.dβ).eval β θ
    simp only [h1, ← map_dβ]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 1).dθ.eval β θ =
      ((polarTable (polarOverwrite aR)).dθ).eval β θ
    simp only [h1, ← map_dθ]
    exact eval_map _ hf _ _ _
  · change (polarDivSinβθ B.velocityTrig).eval β θ =
      (divSinθ (divSinβ (polarTable (polarOverwrite aR)))).eval β θ
    simp only [polarDivSinβθ, h1, ← map_divSinβ, ← map_divSinθ]
    exact eval_map _ hf _ _ _
  · change (polarDivSinβθ B.velocityTrig).dθ.eval β θ =
      ((divSinθ (divSinβ (polarTable (polarOverwrite aR)))).dθ).eval β θ
    simp only [polarDivSinβθ, h1, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
    exact eval_map _ hf _ _ _
  · change (polarDivSinβθ B.velocityTrig).dθ.dθ.eval β θ =
      ((divSinθ (divSinβ (polarTable (polarOverwrite aR)))).dθ.dθ).eval β θ
    simp only [polarDivSinβθ, h1, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 2).eval β θ =
      (swirlTable aS).eval β θ
    simp only [h2]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 2).dβ.eval β θ =
      ((swirlTable aS).dβ).eval β θ
    simp only [h2, ← map_dβ]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 2).dβ.dβ.eval β θ =
      ((swirlTable aS).dβ.dβ).eval β θ
    simp only [h2, ← map_dβ]
    exact eval_map _ hf _ _ _
  · change (B.velocityTrig 2).dθ.eval β θ =
      ((swirlTable aS).dθ).eval β θ
    simp only [h2, ← map_dθ]
    exact eval_map _ hf _ _ _
  · change (swirlDivSinθ B.velocityTrig).eval β θ =
      (divSinθ (swirlTable aS)).eval β θ
    simp only [swirlDivSinθ, h2, ← map_divSinθ]
    exact eval_map _ hf _ _ _
  · change (swirlDivSinβθ B.velocityTrig).eval β θ =
      (divSinθ (divSinβ (swirlTable aS))).eval β θ
    simp only [swirlDivSinβθ, h2, ← map_divSinβ, ← map_divSinθ]
    exact eval_map _ hf _ _ _
  · change (swirlDivSinβθ B.velocityTrig).dθ.eval β θ =
      ((divSinθ (divSinβ (swirlTable aS))).dθ).eval β θ
    simp only [swirlDivSinβθ, h2, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
    exact eval_map _ hf _ _ _
  · change (swirlDivSinβθ B.velocityTrig).dθ.dθ.eval β θ =
      ((divSinθ (divSinβ (swirlTable aS))).dθ.dθ).eval β θ
    simp only [swirlDivSinβθ, h2, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
    exact eval_map _ hf _ _ _
  · change B.pressureTrig.eval β θ =
      (pressureTable aP).eval β θ
    simp only [hp]
    exact eval_map _ hf _ _ _
  · change B.pressureTrig.dβ.eval β θ =
      ((pressureTable aP).dβ).eval β θ
    simp only [hp, ← map_dβ]
    exact eval_map _ hf _ _ _
  · change B.pressureTrig.dθ.eval β θ =
      ((pressureTable aP).dθ).eval β θ
    simp only [hp, ← map_dθ]
    exact eval_map _ hf _ _ _

/-- Changing the arrays by `ΔR`, `ΔP`, `ΔS` and `ΔA` changes each factor by at most the `ℓ¹`
norm of the factor table of the changes, for every `M` and `L`. -/
theorem abs_eval_factorTable_add_sub_le (aR ΔR : Fin M → Fin L → ℚ)
    (bP ΔP : Fin (M + 1) → Fin L → ℚ) (aS ΔS aP ΔA : Fin M → Fin L → ℚ) (β θ : ℝ) {t : ℕ}
    (ht : t < 26) :
    |(factorTable (aR + ΔR) (bP + ΔP) (aS + ΔS) (aP + ΔA) t).2.2.eval β θ -
        (factorTable aR bP aS aP t).2.2.eval β θ| ≤
      (factorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm := by
  interval_cases t
  · change |(radialTable (aR + ΔR)).eval β θ -
        (radialTable aR).eval β θ| ≤
      (radialTable ΔR).l1Norm
    simp only [radialTable_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((radialTable (aR + ΔR)).dβ).eval β θ -
        ((radialTable aR).dβ).eval β θ| ≤
      ((radialTable ΔR).dβ).l1Norm
    simp only [radialTable_add, dβ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((radialTable (aR + ΔR)).dβ.dβ).eval β θ -
        ((radialTable aR).dβ.dβ).eval β θ| ≤
      ((radialTable ΔR).dβ.dβ).l1Norm
    simp only [radialTable_add, dβ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((radialTable (aR + ΔR)).dθ).eval β θ -
        ((radialTable aR).dθ).eval β θ| ≤
      ((radialTable ΔR).dθ).l1Norm
    simp only [radialTable_add, dθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |(divSinβ (radialTable (aR + ΔR))).eval β θ -
        (divSinβ (radialTable aR)).eval β θ| ≤
      (divSinβ (radialTable ΔR)).l1Norm
    simp only [radialTable_add, divSinβ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((divSinβ (radialTable (aR + ΔR))).dθ).eval β θ -
        ((divSinβ (radialTable aR)).dθ).eval β θ| ≤
      ((divSinβ (radialTable ΔR)).dθ).l1Norm
    simp only [radialTable_add, dθ_add, divSinβ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |(divSinθ (divSinβ (radialTable (aR + ΔR))).dθ).eval β θ -
        (divSinθ (divSinβ (radialTable aR)).dθ).eval β θ| ≤
      (divSinθ (divSinβ (radialTable ΔR)).dθ).l1Norm
    simp only [radialTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((divSinθ (divSinβ (radialTable (aR + ΔR))).dθ).dθ).eval β θ -
        ((divSinθ (divSinβ (radialTable aR)).dθ).dθ).eval β θ| ≤
      ((divSinθ (divSinβ (radialTable ΔR)).dθ).dθ).l1Norm
    simp only [radialTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |(polarTable (bP + ΔP)).eval β θ -
        (polarTable bP).eval β θ| ≤
      (polarTable ΔP).l1Norm
    simp only [polarTable_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((polarTable (bP + ΔP)).dβ).eval β θ -
        ((polarTable bP).dβ).eval β θ| ≤
      ((polarTable ΔP).dβ).l1Norm
    simp only [polarTable_add, dβ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((polarTable (bP + ΔP)).dβ.dβ).eval β θ -
        ((polarTable bP).dβ.dβ).eval β θ| ≤
      ((polarTable ΔP).dβ.dβ).l1Norm
    simp only [polarTable_add, dβ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((polarTable (bP + ΔP)).dθ).eval β θ -
        ((polarTable bP).dθ).eval β θ| ≤
      ((polarTable ΔP).dθ).l1Norm
    simp only [polarTable_add, dθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |(divSinθ (divSinβ (polarTable (bP + ΔP)))).eval β θ -
        (divSinθ (divSinβ (polarTable bP))).eval β θ| ≤
      (divSinθ (divSinβ (polarTable ΔP))).l1Norm
    simp only [polarTable_add, divSinβ_add, divSinθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((divSinθ (divSinβ (polarTable (bP + ΔP)))).dθ).eval β θ -
        ((divSinθ (divSinβ (polarTable bP))).dθ).eval β θ| ≤
      ((divSinθ (divSinβ (polarTable ΔP))).dθ).l1Norm
    simp only [polarTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((divSinθ (divSinβ (polarTable (bP + ΔP)))).dθ.dθ).eval β θ -
        ((divSinθ (divSinβ (polarTable bP))).dθ.dθ).eval β θ| ≤
      ((divSinθ (divSinβ (polarTable ΔP))).dθ.dθ).l1Norm
    simp only [polarTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |(swirlTable (aS + ΔS)).eval β θ -
        (swirlTable aS).eval β θ| ≤
      (swirlTable ΔS).l1Norm
    simp only [swirlTable_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((swirlTable (aS + ΔS)).dβ).eval β θ -
        ((swirlTable aS).dβ).eval β θ| ≤
      ((swirlTable ΔS).dβ).l1Norm
    simp only [swirlTable_add, dβ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((swirlTable (aS + ΔS)).dβ.dβ).eval β θ -
        ((swirlTable aS).dβ.dβ).eval β θ| ≤
      ((swirlTable ΔS).dβ.dβ).l1Norm
    simp only [swirlTable_add, dβ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((swirlTable (aS + ΔS)).dθ).eval β θ -
        ((swirlTable aS).dθ).eval β θ| ≤
      ((swirlTable ΔS).dθ).l1Norm
    simp only [swirlTable_add, dθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |(divSinθ (swirlTable (aS + ΔS))).eval β θ -
        (divSinθ (swirlTable aS)).eval β θ| ≤
      (divSinθ (swirlTable ΔS)).l1Norm
    simp only [swirlTable_add, divSinθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |(divSinθ (divSinβ (swirlTable (aS + ΔS)))).eval β θ -
        (divSinθ (divSinβ (swirlTable aS))).eval β θ| ≤
      (divSinθ (divSinβ (swirlTable ΔS))).l1Norm
    simp only [swirlTable_add, divSinβ_add, divSinθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((divSinθ (divSinβ (swirlTable (aS + ΔS)))).dθ).eval β θ -
        ((divSinθ (divSinβ (swirlTable aS))).dθ).eval β θ| ≤
      ((divSinθ (divSinβ (swirlTable ΔS))).dθ).l1Norm
    simp only [swirlTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((divSinθ (divSinβ (swirlTable (aS + ΔS)))).dθ.dθ).eval β θ -
        ((divSinθ (divSinβ (swirlTable aS))).dθ.dθ).eval β θ| ≤
      ((divSinθ (divSinβ (swirlTable ΔS))).dθ.dθ).l1Norm
    simp only [swirlTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |(pressureTable (aP + ΔA)).eval β θ -
        (pressureTable aP).eval β θ| ≤
      (pressureTable ΔA).l1Norm
    simp only [pressureTable_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((pressureTable (aP + ΔA)).dβ).eval β θ -
        ((pressureTable aP).dβ).eval β θ| ≤
      ((pressureTable ΔA).dβ).l1Norm
    simp only [pressureTable_add, dβ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _
  · change |((pressureTable (aP + ΔA)).dθ).eval β θ -
        ((pressureTable aP).dθ).eval β θ| ≤
      ((pressureTable ΔA).dθ).l1Norm
    simp only [pressureTable_add, dθ_add, eval_add, add_sub_cancel_left]
    exact abs_eval_le_l1Norm _ _ _

end NavierStokes.Nonuniqueness.Exact.Residual
