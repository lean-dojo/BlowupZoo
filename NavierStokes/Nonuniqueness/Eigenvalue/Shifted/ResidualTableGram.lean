/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramFinal
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualSplit

/-!
# The Gram enclosure of the residuals of a family less its tables `Q`

For a residual certificate `ℛ` of a family `𝒟` whose table rows are the rows `Q k m` of a table
(`ℛ.kernel.dataRow (4 + k) m = Q k m`), the subtracted table of the kernel is `qTable Q`
(`storedP_eq_qTable`), so `residualGram_enclosure` encloses the Gram matrix of the residuals
`tableResidual 𝒟 Q` of the fields less their tables, with the centers `residualCenter ℛ a b` and
the radii `residualRadius ℛ a b`, in the form of the hypothesis of `shiftedResidual_pairing_le`
(**`abs_integral_inner_tableResidual_sub_le`**). With the weights `σ_j = 4 κ_j` of the shifted
families and `c² = 1/(4π)`, the weighted radii are at most `ε` when the rational check
`residualEpsOk ℛ ε` passes (`weighted_residualRadius_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open MeasureTheory FiniteRank
open Determinant (oddTableField gramRad storedP storedPCoeff oddPSlot)
open Eigenvalue (ampKHi)
open scoped RealInnerProductSpace

set_option linter.missingDocs true

variable {𝒟 : TableFamily} (ℛ : ResidualCertificate 𝒟)

/-- The center of the Gram entry of the residuals of the fields `a ≤ b` less their tables. -/
def residualCenter (a b : ℕ) : ℝ :=
  4 * Real.pi * 22 ^ 3 * ((gramCenter ℛ.toResidualGrams a b : ℝ) / 2 ^ 80)

/-- The radius of the Gram entry of the residuals of the fields `a ≤ b` less their tables. -/
def residualRadius (a b : ℕ) : ℝ :=
  4 * Real.pi * 22 ^ 3 * ((finalErr ℛ a b : ℝ) + (gramRad : ℝ) / 2 ^ 80)

/-- The subtracted table of the kernel is the table of its rows. -/
theorem storedP_eq_qTable {Q : ℕ → ℕ → ℕ}
    (hQ : ∀ k < 3, ∀ m < 301, ℛ.kernel.dataRow (4 + k) m = Q k m) (a : ℕ) (k : Fin 3) :
    storedP ℛ.kernel a k = qTable Q a k := by
  unfold storedP qTable
  congr 2
  funext k m l
  simp only [storedPCoeff, qCoeff, oddPSlot, hQ k k.isLt m m.isLt]

/-- **The Gram enclosure of the residuals of a family less its tables.** -/
theorem abs_integral_inner_tableResidual_sub_le (hℛ : ℛ.Checked) {Q : ℕ → ℕ → ℕ}
    (hQ : ∀ k < 3, ∀ m < 301, ℛ.kernel.dataRow (4 + k) m = Q k m) :
    ∀ a b : ℕ, a ≤ b → b < 25 →
      |(∫ x, ⟪tableResidual 𝒟 Q a x, tableResidual 𝒟 Q b x⟫) - residualCenter ℛ a b| ≤
        residualRadius ℛ a b := by
  intro a b hab hb
  have h := residualGram_enclosure ℛ hℛ hab hb
  simp only [storedP_eq_qTable ℛ hQ] at h
  exact h

/-- The check that the weighted radii of the Gram enclosure, with the weights `4 κ_j`, are at
most `ε`. -/
def residualEpsOk (ε : ℚ) : Bool :=
  (List.finRange 25).all fun a ↦ (List.finRange 25).all fun b ↦
    decide (16 * ampKHi a b * (22 ^ 3 * (finalErr ℛ (min (a : ℕ) b) (max (a : ℕ) b) +
      (gramRad : ℚ) / 2 ^ 80)) ≤ ε)

/-- **The weighted radii.** With the weights `σ_j = 4 κ_j` and `c² = 1/(4π)`, every weighted
radius `|σ_a σ_b| c² residualRadius` is at most `ε` when the check passes. -/
theorem weighted_residualRadius_le {ε : ℚ} (h : residualEpsOk ℛ ε = true) (a b : Fin 25) :
    |shiftedWeight a * shiftedWeight b| * Ball.eigenvectorNormalization ^ 2 *
      residualRadius ℛ (min a b) (max a b) ≤ (ε : ℝ) := by
  unfold residualEpsOk at h
  rw [List.all_eq_true] at h
  have h2 := h a (List.mem_finRange a)
  rw [List.all_eq_true] at h2
  have h3 := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true (h2 b (List.mem_finRange b)))
  push_cast at h3
  have hk := Eigenvalue.oddDualWeight_mul_le a b
  have hr : (0 : ℝ) ≤ 22 ^ 3 * ((finalErr ℛ (min (a : ℕ) b) (max (a : ℕ) b) : ℝ) +
      (gramRad : ℝ) / 2 ^ 80) := by
    have : (0 : ℝ) ≤ (finalErr ℛ (min (a : ℕ) b) (max (a : ℕ) b) : ℝ) := by
      unfold finalErr; positivity
    positivity
  have e : |shiftedWeight a * shiftedWeight b| * Ball.eigenvectorNormalization ^ 2 *
      residualRadius ℛ (min a b) (max a b) = 16 * |Eigenvalue.oddDualWeight a *
        Eigenvalue.oddDualWeight b| * (22 ^ 3 * ((finalErr ℛ (min (a : ℕ) b) (max (a : ℕ) b) : ℝ) +
          (gramRad : ℝ) / 2 ^ 80)) := by
    rw [Ball.eigenvectorNormalization_sq, residualRadius, shiftedWeight, shiftedWeight,
      show 4 * Eigenvalue.oddDualWeight a * (4 * Eigenvalue.oddDualWeight b) =
        16 * (Eigenvalue.oddDualWeight a * Eigenvalue.oddDualWeight b) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    field_simp
  rw [e]
  calc _ ≤ 16 * ((ampKHi a b : ℚ) : ℝ) * (22 ^ 3 * ((finalErr ℛ (min (a : ℕ) b) (max (a : ℕ) b) :
        ℝ) + (gramRad : ℝ) / 2 ^ 80)) := by gcongr
    _ ≤ _ := h3

end NavierStokes.Nonuniqueness.Shifted
