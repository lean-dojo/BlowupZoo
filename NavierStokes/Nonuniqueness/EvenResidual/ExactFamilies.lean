/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.FamilyValues
public import NavierStokes.Nonuniqueness.EvenResidual.PressureLaurent
public import NavierStokes.Nonuniqueness.EvenResidual.AngularNumerators
public import NavierStokes.Nonuniqueness.Determinant.ResidualExactSeries

/-!
# The families of the even kernel are the analytic rows

The twelve families of the even kernel at the angular index `l < 150` are, slot by slot, the
Laurent rows on the window `300` of the profile families (the scalar rows `S_l`, the polar rows
and their derivatives over `-2μ_l`, the swirl rows, derivatives and quotients), the swirl
Laplacian numerators (`evenSwirlLapLaurent`), the pressure rows `cos 2lθ` and their derivatives,
`μ_l S_l`, `-P_l / 2` and the rows `sin 2lθ` (`evFamExactAt_eq`, the rows `evFamRow`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis Finset NavierStokes.Nonuniqueness.Determinant NavierStokes.SpectralProfile

/-- `μ_l = (2l+2)(2l+3)`. -/
abbrev evMuR (l : ℕ) : ℝ := (2 * (l : ℝ) + 2) * (2 * l + 3)

/-- The analytic rows of the twelve kernel families at the angular index `l`. -/
def evFamRow (f : ℕ) (l : Fin 150) : ℕ → ℝ :=
  match f with
  | 0 => profScalarLaurent 150 l
  | 1 => fun t ↦ -(2 * evMuR l)⁻¹ * profPolarLaurent 150 l t
  | 2 => fun t ↦ -(2 * evMuR l)⁻¹ * profPolarDerivLaurent 150 l t
  | 3 => profSwirlLaurent 150 l
  | 4 => evenSwirlLapLaurent 150 l
  | 5 => profSwirlDerivLaurent 150 l
  | 6 => profSwirlQuotLaurent 150 l
  | 7 => pressLaurent 150 l
  | 8 => pressDerivLaurent 150 l
  | 9 => fun t ↦ evMuR l * profScalarLaurent 150 l t
  | 10 => fun t ↦ -(1 / 2) * profPolarLaurent 150 l t
  | _ => sinLaurent 300 (2 * l) 1

section Rows

variable {l : ℕ} (hl : l < 150) (t : ℕ)
include hl

omit hl in
private theorem res_row {f : ℕ} (hf : evFamIsRes f = true) :
    evFamExactAt f l t = resFamExact (evFamIdx f) l t := by
  unfold evFamExactAt
  rw [hf, Bool.cond_true]

omit hl in
private theorem even_row {f : ℕ} (hf : evFamIsRes f = false) :
    evFamExactAt f l t = evenFamExact (evFamIdx f) l t := by
  unfold evFamExactAt
  rw [hf, Bool.cond_false]

/-- For `l < 150`, even family 2 is the swirl angular-Laplacian row, including all lower odd modes
and the final eigenvalue-weighted sine mode. -/
theorem evenFamExact_two :
    evenFamExact 2 l t = evenSwirlLapLaurent 150 ⟨l, hl⟩ t := by
  simp only [evenFamExact, evenNum, evenDen, evenSwirlLapLaurent, Bool.cond_eq_ite,
    Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq,
    resSide_eq]
  by_cases h1 : tDist (2 * 150) t % 2 = 1 ∧ tDist (2 * 150) t < 2 * l + 1
  · rw [sum_range_sinLaurent _ _ (fun k ↦ 2 * k + 1) _ _ (tDist (2 * 150) t / 2)
      fun k _ ↦ by omega]
    simp only [sinLaurent_eq_ite]
    generalize tDist (2 * 150) t = d at *
    have hd2 : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show d = 2 * (d / 2) + 1 by omega)
    split_ifs <;> first | omega | (push_cast; linarith)
  · rw [sum_range_sinLaurent _ _ (fun k ↦ 2 * k + 1) _ _ l fun k _ ↦ by omega]
    simp only [sinLaurent_eq_ite]
    split_ifs <;> first | omega | (push_cast; ring)

/-- For `l < 150`, even family 3 is the pressure cosine row at frequency `2*l`, including the
constant mode when `l = 0`. -/
theorem evenFamExact_three : evenFamExact 3 l t = pressLaurent 150 ⟨l, hl⟩ t := by
  simp only [evenFamExact, evenNum, evenDen, pressLaurent, Bool.cond_eq_ite, Bool.and_eq_true,
    Nat.beq_eq, Nat.blt_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, cosLaurent_eq_ite]
  split_ifs <;> first | omega | norm_num

/-- For `l < 150`, even family 4 is the angular derivative of the pressure cosine row; its
zero-frequency case is the zero row. -/
theorem evenFamExact_four : evenFamExact 4 l t = pressDerivLaurent 150 ⟨l, hl⟩ t := by
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0
    simp [evenFamExact, evenNum, evenDen, pressDerivLaurent, sinLaurent]
  · simp only [evenFamExact, evenNum, evenDen, pressDerivLaurent, Bool.cond_eq_ite,
      Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq,
      resSide_eq, sinLaurent_eq_ite]
    split_ifs <;> first | omega | (push_cast; ring)

/-- For `l < 150`, even family 5 is the unit sine row at frequency `2*l` on center 300, with the
zero mode interpreted as zero. -/
theorem evenFamExact_five : evenFamExact 5 l t = sinLaurent 300 (2 * l) 1 t := by
  simp only [evenFamExact, evenNum, evenDen, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq,
    Nat.blt_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, resSide_eq, sinLaurent_eq_ite,
    Nat.reduceMul]
  split_ifs <;> first | omega | norm_num

/-- Even family 0 is the scalar angular row multiplied by `μ_l = (2*l+2)*(2*l+3)`, on every Laurent
slot for `l < 150`. -/
theorem evenFamExact_zero : evenFamExact 0 l t = evMuR l * profScalarLaurent 150 ⟨l, hl⟩ t := by
  have h := resFamExact_eq (f := 11) (by norm_num) hl t
  rw [resFamExact, dite_eq_left hl] at h
  simp only at h
  rw [h]
  have hn : evenNum 0 l t = (evenMu l : ℤ) * resNum 11 l t := by
    simp only [evenNum, resNum, Bool.cond_eq_ite, Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte]
    split_ifs <;> push_cast <;> ring
  unfold evenFamExact
  rw [hn, show evenDen 0 l = resDen 11 l from rfl]
  simp only [evenMu, evMuR]
  push_cast
  ring

/-- Even family 1 is negative one half of the polar angular row. Its exact rational denominator
cancels the eigenvalue normalization used by the residual family. -/
theorem evenFamExact_one :
    evenFamExact 1 l t = -(1 / 2) * profPolarLaurent 150 ⟨l, hl⟩ t := by
  have h := resFamExact_eq (f := 13) (by norm_num) hl t
  rw [resFamExact, dite_eq_left hl] at h
  simp only at h
  have hμ : (2 * (l : ℝ) + 2) * (2 * l + 3) ≠ 0 := by positivity
  have hP : profPolarLaurent 150 ⟨l, hl⟩ t =
      -(2 * ((2 * (l : ℝ) + 2) * (2 * l + 3))) * ((resNum 13 l t : ℝ) / resDen 13 l) := by
    rw [← h]
    field_simp
  rw [hP]
  have hn : evenNum 1 l t = resNum 13 l t := by
    simp only [evenNum, resNum, Bool.cond_eq_ite, Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte]
  unfold evenFamExact
  rw [hn, show evenDen 1 l = 2 * evenConvDen l from rfl,
    show resDen 13 l = evenConvDen l * (2 * ((2 * l + 2) * (2 * l + 3))) from rfl]
  have hd : (evenConvDen l : ℝ) ≠ 0 := by unfold evenConvDen; positivity
  push_cast
  field_simp

/-- **The families of the even kernel are the analytic rows.** -/
theorem evFamExactAt_eq {f : ℕ} (hf : f < 12) :
    evFamExactAt f l t = evFamRow f ⟨l, hl⟩ t := by
  interval_cases f
  · rw [res_row t rfl]; simp [resFamExact, hl, evFamRow, evFamIdx]
  · rw [res_row t rfl]; simp [resFamExact, hl, evFamRow, evFamIdx, evMuR]
  · rw [res_row t rfl]; simp [resFamExact, hl, evFamRow, evFamIdx, evMuR]
  · rw [res_row t rfl]; simp [resFamExact, hl, evFamRow, evFamIdx]
  · rw [even_row t rfl]; exact evenFamExact_two hl t
  · rw [res_row t rfl]; simp [resFamExact, hl, evFamRow, evFamIdx]
  · rw [res_row t rfl]; simp [resFamExact, hl, evFamRow, evFamIdx]
  · rw [even_row t rfl]; exact evenFamExact_three hl t
  · rw [even_row t rfl]; exact evenFamExact_four hl t
  · rw [even_row t rfl]; exact evenFamExact_zero hl t
  · rw [even_row t rfl]; exact evenFamExact_one hl t
  · rw [even_row t rfl]; exact evenFamExact_five hl t

end Rows

end NavierStokes.Nonuniqueness.EvenResidual
