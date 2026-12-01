/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualProgram
public import NavierStokes.Nonuniqueness.Profile.ResidualAssembly
public import NavierStokes.Nonuniqueness.Profile.CandidateTrig

/-!
# The factor tables of the residual as one family

The 26 factor tables of the node formula, for rational coefficient arrays of the radial, polar,
swirl and pressure components, form one family indexed by the factor (`residualFactorTable`),
each with its own degrees. The whole family has the properties that the program and the
candidate need: the packed factor rows are within `2 ^ -156` of the tables with the stored
modes (`abs_approxEval_residualFactorTable_sub_le`); the factor values of a candidate with
these arrays are the evaluations of the tables, with the overwritten polar array
(`exactNodeVars_eq_residualFactorTable`); and changing the arrays changes each factor by at most
the `ℓ¹` norm of the factor table of the changes (`abs_eval_residualFactorTable_add_sub_le`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig

variable {M : ℕ}

/-- The polar-table construction is additive in its coefficient array. -/
theorem CompactifiedTrig.polarTable_add {L : ℕ} {R : Type} [Field R]
    (a b : Fin (M + 1) → Fin L → R) : polarTable (a + b) = polarTable a + polarTable b := by
  simp only [polarTable, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

/-- The radial-table construction is additive in its coefficient array. -/
theorem CompactifiedTrig.radialTable_add {L : ℕ} {R : Type} [Field R]
    (a b : Fin M → Fin L → R) : radialTable (a + b) = radialTable a + radialTable b := by
  simp only [radialTable, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

/-- The swirl-table construction is additive in its coefficient array. -/
theorem CompactifiedTrig.swirlTable_add {L : ℕ} {R : Type} [Field R]
    (a b : Fin M → Fin L → R) : swirlTable (a + b) = swirlTable a + swirlTable b := by
  simp only [swirlTable, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

/-- The pressure-table construction is additive in its coefficient array. -/
theorem CompactifiedTrig.pressureTable_add {L : ℕ} {R : Type} [Field R]
    (a b : Fin M → Fin L → R) : pressureTable (a + b) = pressureTable a + pressureTable b := by
  simp only [pressureTable, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

/-- The 26 factor tables of rational arrays in the order of the node formula, with their
degrees: radial `aR`, polar `bP`, swirl `aS` and pressure `aP`. -/
noncomputable def residualFactorTable (aR : Fin M → Fin 150 → ℚ) (bP : Fin (M + 1) → Fin 150 → ℚ)
    (aS aP : Fin M → Fin 150 → ℚ) (t : ℕ) : Σ Mβ Mθ : ℕ, TrigPoly2 Mβ Mθ ℚ :=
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

set_option exponentiation.threshold 1024 in
/-- Every packed factor row is within `2 ^ -156` of its table with the stored modes. -/
theorem abs_approxEval_residualFactorTable_sub_le {N lit : ℕ} (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (hpol : PackedRows (M + 1) polRow) (hsw : PackedRows M swRow)
    (hpr : PackedRows M prRow) (j : ℕ) {n : ℕ} (hn : n < 613) {t : ℕ} (ht : t < 26) :
    |(residualFactorTable (rowArray M radRow) (rowArray (M + 1) polRow) (rowArray M swRow)
        (rowArray M prRow) t).2.2.approxEval (betaModesOf N lit j)
        (betaModesOf 612 trigTableLiteral612 n) -
      (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j t) : ℝ) /
        2 ^ 244| ≤ 1 / 2 ^ 156 := by
  interval_cases t
  · exact abs_approxEval_sub_residualFactorRow_0 hRb hrad j hn
  · exact abs_approxEval_sub_residualFactorRow_1 hRb hrad j hn
  · exact abs_approxEval_sub_residualFactorRow_2 hRb hrad j hn
  · exact abs_approxEval_sub_residualFactorRow_3 hRb hrad j hn
  · exact abs_approxEval_sub_residualFactorRow_4 hM hRb hrad j hn
  · exact abs_approxEval_sub_residualFactorRow_5 hM hRb hrad j hn
  · exact abs_approxEval_sub_residualFactorRow_6 hM hRb hrad j hn
  · exact abs_approxEval_sub_residualFactorRow_7 hM hRb hrad j hn
  · exact abs_approxEval_sub_residualFactorRow_8 hRb hpol j hn
  · exact abs_approxEval_sub_residualFactorRow_9 hRb hpol j hn
  · exact abs_approxEval_sub_residualFactorRow_10 hRb hpol j hn
  · exact abs_approxEval_sub_residualFactorRow_11 hRb hpol j hn
  · exact abs_approxEval_sub_residualFactorRow_12 hM hRb hpol j hn
  · exact abs_approxEval_sub_residualFactorRow_13 hM hRb hpol j hn
  · exact abs_approxEval_sub_residualFactorRow_14 hM hRb hpol j hn
  · exact abs_approxEval_sub_residualFactorRow_15 hRb hsw j hn
  · exact abs_approxEval_sub_residualFactorRow_16 hRb hsw j hn
  · exact abs_approxEval_sub_residualFactorRow_17 hRb hsw j hn
  · exact abs_approxEval_sub_residualFactorRow_18 hRb hsw j hn
  · exact abs_approxEval_sub_residualFactorRow_19 hRb hsw j hn
  · exact abs_approxEval_sub_residualFactorRow_20 hM hRb hsw j hn
  · exact abs_approxEval_sub_residualFactorRow_21 hM hRb hsw j hn
  · exact abs_approxEval_sub_residualFactorRow_22 hRb hsw j hn
  · exact abs_approxEval_sub_residualFactorRow_23 hRb hpr j hn
  · exact abs_approxEval_sub_residualFactorRow_24 hRb hpr j hn
  · exact abs_approxEval_sub_residualFactorRow_25 hRb hpr j hn

/-- The factor values of a candidate with rational arrays are the evaluations of the factor
tables, with the overwritten polar array. -/
theorem exactNodeVars_eq_residualFactorTable (B : CandidateCoefficients M 150)
    {aR aS aP : Fin M → Fin 150 → ℚ} (hR : B.radial = fun m l ↦ (aR m l : ℝ))
    (hS : B.swirl = fun m l ↦ (aS m l : ℝ)) (hP : B.pressure = fun m l ↦ (aP m l : ℝ))
    (β θ : ℝ) {t : ℕ} (ht : t < 26) :
    exactNodeVars B β θ (t + 4) =
      (residualFactorTable aR (polarOverwrite aR) aS aP t).2.2.eval β θ := by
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
norm of the factor table of the changes. -/
theorem abs_eval_residualFactorTable_add_sub_le (aR ΔR : Fin M → Fin 150 → ℚ)
    (bP ΔP : Fin (M + 1) → Fin 150 → ℚ) (aS ΔS aP ΔA : Fin M → Fin 150 → ℚ) (β θ : ℝ) {t : ℕ}
    (ht : t < 26) :
    |(residualFactorTable (aR + ΔR) (bP + ΔP) (aS + ΔS) (aP + ΔA) t).2.2.eval β θ -
        (residualFactorTable aR bP aS aP t).2.2.eval β θ| ≤
      (residualFactorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm := by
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

end NavierStokes.SpectralProfile
