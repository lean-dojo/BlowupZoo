/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddGram
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenGram
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Odd
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Even

/-!
# The Gram enclosures of the compensated fields

The ball integrals `H_ij = ∫_{B(0,32)} ⟪Q ψ̄_i, Q ψ̄_j⟫` of the approximate eigenfunctions of both
sectors lie within `10 ^ (-6) + 2 ^ (-58)` (odd, `oddGram_mem`) and `4 · 10 ^ (-6) + 2 ^ (-58)`
(even, `evenGram_mem`) of the centres `oddGramCenterNum i j / 2 ^ 60` and
`evenGramCenterNum i j / 2 ^ 60`: the shape of the hypothesis `hH` of the capture certificates.
A table of numerators on the grid `2 ^ (-60)` within `D` units of the even centres satisfies the
enclosure with radius `2 ^ (-14)` whenever `4 · 10 ^ (-6) + 2 ^ (-58) + D / 2 ^ 60 ≤ 2 ^ (-14)`
(`evenGram_hH_of_table`).

The data, group rows, shards and totals of the Gram kernel of `Ball/QGram/` are written by
`gram-data.py`, `gram-groups.py`, `gram-shards.py` and `gram-totals.py` in `Computation/Ball`, and
`Computation/CaptureCertificates/capture-lean-gram.py` turns these enclosures into the `gram`
field of the capture certificates.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

/-- **The odd Gram enclosure.** -/
theorem oddGram_mem (i j : Fin 25) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (oddApproximateEigenfunction i x),
          publishedCompensation.cartesianOperator x (oddApproximateEigenfunction j x)⟫) -
      (oddGramCenterNum i j : ℝ) / 2 ^ 60| ≤ 1 / 10 ^ 6 + 1 / 2 ^ 58 :=
  oddGram_mem_of oddRate_le i j

/-- **The even Gram enclosure.** -/
theorem evenGram_mem (i j : Fin 19) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (evenApproximateEigenfunction i x),
          publishedCompensation.cartesianOperator x (evenApproximateEigenfunction j x)⟫) -
      (evenGramCenterNum i j : ℝ) / 2 ^ 60| ≤ 4 / 10 ^ 6 + 1 / 2 ^ 58 :=
  evenGram_mem_of evenRate_le i j

/-- **The even Gram entries around another table.** -/
theorem evenGram_hH_of_table {T : Fin 19 → Fin 19 → ℤ} {D : ℕ}
    (hT : ∀ i j, |T i j - evenGramCenterNum i j| ≤ D)
    (hD : 4 / 10 ^ 6 + 1 / 2 ^ 58 + (D : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 14) (i j : Fin 19) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (evenApproximateEigenfunction i x),
          publishedCompensation.cartesianOperator x (evenApproximateEigenfunction j x)⟫) -
      (T i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14 := by
  have h1 := evenGram_mem i j
  have h2 : |(T i j : ℝ) / 2 ^ 60 - (evenGramCenterNum i j : ℝ) / 2 ^ 60| ≤ (D : ℝ) / 2 ^ 60 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hT i j) (by positivity)
  calc _ ≤ _ := abs_sub_le _ ((evenGramCenterNum i j : ℝ) / 2 ^ 60) _
    _ ≤ _ := by rw [abs_sub_comm ((T i j : ℝ) / 2 ^ 60)] at h2; linarith

end NavierStokes.Nonuniqueness.Ball
