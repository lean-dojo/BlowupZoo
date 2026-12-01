/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyEnclosure

/-!
# The amplification bound of a family from its energy enclosure

Let the frozen fields of a `Shifted.TableFamily 𝒟`, with the weights `4 κ_j`, have energy Gram
values within `7264` of the stored centers `E` (the conclusion of
`frozenEnergy_enclosure_of_totals`). A sandwich certificate `g B - B A B ⪰ 0` at `2^-30` for
`B = E + 25 · 7264 · 1` and `A = Q + 25 eQ 1`, with the dual Gram enclosure `amp_hQ` of the route
(the dual fields do not depend on the family), gives the amplification hypothesis of
`Eigenvalue.exists_unstable_eigen_mem_Ioo_of_fields` for every `t ≥ 1 + √(g / c)`
(**`amplification_of_enclosure`**, by `Determinant.tG_le_odd`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Shifted

open NavierStokes.Selfsimilar CAS.Numerics Determinant Eigenvalue

set_option linter.missingDocs true

/-- The stored centers as a matrix of numerators at `2^-30`. -/
def centerMatrix (center : ℕ) (i j : Fin 25) : ℤ := centerNum center i j

/-- **The amplification bound of a family** from the energy enclosure of its frozen fields with
the weights `4 κ_j` and a sandwich certificate. -/
theorem amplification_of_enclosure (𝒟 : TableFamily) {center : ℕ}
    (hE : ∀ a b : Fin 25, |4 * oddDualWeight a * (4 * oddDualWeight b) *
        (4 * Real.pi * frozenCandidate.scale ^ 3 *
          ((𝒟.frozenField a).gradientNodeSum (𝒟.frozenField b) 304 301 +
            (Frozen.energyWeight : ℝ) * (𝒟.frozenField a).massNodeSum (𝒟.frozenField b) 304 301)) -
        (centerVal center a b : ℝ)| ≤ 7264)
    {BA L : Fin 25 → Fin 25 → ℤ} {d : Fin 25 → ℕ} {g : ℤ} (hg : 0 ≤ g)
    (hcheck : sandwichCheck (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ))
      (shiftDiagNumerator (centerMatrix center) ((25 : ℕ) * (7264 * 2 ^ 30))) BA L d g 30 30 30 0 =
        true)
    {t : ℝ} (ht : 1 + √((g : ℝ) / 2 ^ 30 * (Frozen.energyWeight : ℝ)⁻¹) ≤ t)
    (h : oddTests.weighted Frozen.energyWeight) :
    ‖h + reconstruction (determinantField 𝒟.frozenField 𝒟.frozenField_scale_eq
      fun j ↦ 4 * oddDualWeight j) (oddCoordinates oddTests energyWeight_pos h)‖ ≤ t * ‖h‖ := by
  have hE' : ∀ a b : Fin 25, |4 * oddDualWeight a * (4 * oddDualWeight b) *
      (4 * Real.pi * frozenCandidate.scale ^ 3 *
        ((𝒟.frozenField a).gradientNodeSum (𝒟.frozenField b) 304 301 +
          Frozen.energyWeight * (𝒟.frozenField a).massNodeSum (𝒟.frozenField b) 304 301)) -
      dyadicMatrix (centerMatrix center) 30 a b| ≤ ((7264 * 2 ^ 30 : ℤ) : ℝ) / 2 ^ 30 := by
    intro a b
    have e : dyadicMatrix (centerMatrix center) 30 a b = (centerVal center a b : ℝ) := by
      simp only [dyadicMatrix, Matrix.of_apply, centerMatrix, centerVal]
      push_cast
      ring
    rw [e]
    convert hE a b using 1
    push_cast
    ring
  exact Determinant.tG_le_odd oddTests energyWeight_pos 𝒟.frozenField
    (scale_pos_of_eq 𝒟.frozenField 𝒟.frozenField_scale_eq)
    (fun j ↦ velocityH1_mem_oddTests (𝒟.frozenField j)
      (scale_pos_of_eq 𝒟.frozenField 𝒟.frozenField_scale_eq j))
    _ oddDualField memLp_oddDualField 𝒟.frozenField_scale_eq (N := 304) (P := 301)
    (by norm_num) (by norm_num)
    (isSymm_dyadicMatrix (fun i j ↦ centerNum_symm center i j) 30) hE' amp_hQ
    (by positivity) (cert_tG_of_sandwichCheck hcheck) ht h

end NavierStokes.Nonuniqueness.Shifted
