/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.Main

/-!
# The Theorem A letters can be chosen

For every valid window and every design there are Theorem A letters that are valid and satisfy
`Order` at every `ε ≤ 1/4` (`LettersForInhabited.proof`). The witness takes `c_unit = 2`,
`c_cross = 4`, three letters equal to `1` and `c_Q` the maximum of `2` and the sum that `cQ_ge_sum`
asks for.
-/

public section

noncomputable section

namespace AffineCore.TimeRegularity

namespace LettersForInhabited

/-- The witness letters: `c_θ0 = 1`, `c_unit = 2`, `c_Q = max 2 (2 (q₀ + 3)^12 ζ_hi e^(G_hi -
G_lo/2) + c_Λ Λ₁ s_* + 3)`, `c_Dbelow = c_ζ' = 1` and `c_cross = 4`. -/
def lettersForInhabitedWitness (W : StageWindows) (P : DesignParams) : Letters where
  cTheta0 := 1
  cUnit := 2
  cQ := max 2 (2 * ((P.q0 : ℝ) + 3) ^ 12 * W.zetaHi * Real.exp (W.Ghi - W.Glo / 2) +
    P.cLam * P.Lambda1 * P.sStar + 3)
  cDbelow := 1
  cZetaDer := 1
  cCross := 4

/-- The witness letters are valid, every letter being positive. -/
private theorem valid (W : StageWindows) (P : DesignParams) :
    (lettersForInhabitedWitness W P).Valid := by
  have hQ : (0 : ℝ) < max 2 (2 * ((P.q0 : ℝ) + 3) ^ 12 * W.zetaHi * Real.exp (W.Ghi - W.Glo / 2) +
      P.cLam * P.Lambda1 * P.sStar + 3) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact ⟨by norm_num [lettersForInhabitedWitness], by norm_num [lettersForInhabitedWitness], hQ,
    by norm_num [lettersForInhabitedWitness], by norm_num [lettersForInhabitedWitness],
    by norm_num [lettersForInhabitedWitness]⟩

/-- The witness letters satisfy `Order` for every `ε ≤ 1/4`. -/
private theorem order (W : StageWindows) (P : DesignParams) {ε : ℝ}
    (h4 : ε ≤ 1 / 4) : (lettersForInhabitedWitness W P).Order W P ε :=
  ⟨by simp only [lettersForInhabitedWitness]; linarith,
    by simp only [lettersForInhabitedWitness]; linarith,
    by simp only [lettersForInhabitedWitness]; norm_num,
    by simp only [lettersForInhabitedWitness]; nlinarith,
    by simp only [lettersForInhabitedWitness]; exact le_max_left _ _,
    by simp only [lettersForInhabitedWitness]; exact le_max_right _ _⟩

end LettersForInhabited

open TimeRegularity.LettersForInhabited in
/-- `LettersForInhabited`, with the witness letters. -/
theorem LettersForInhabited.proof : LettersForInhabited := fun W _hW P ↦
  ⟨lettersForInhabitedWitness W P, valid W P,
    fun _ _ h4 ↦ order W P h4⟩

end AffineCore.TimeRegularity

end
