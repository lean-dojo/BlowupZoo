/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Certificates

/-!
# The amplification and determinant fields from enclosures

The amplification field of `EigenvalueCertificates` follows from enclosures of the energy and dual
Gram matrices and a sandwich certificate (`amplification_of_enclosures`), and the determinant sign
from an enclosure of the coordinate matrix and a passing `detSignCheck` (`det_neg_of_enclosures`,
and `det_pos_of_enclosures` for the negated matrix).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar

set_option linter.missingDocs true

variable {M L : ℕ} (B : Fin 25 → OddCoefficients M L)
  (hB : ∀ j, (B j).scale = frozenCandidate.scale) (σ : Fin 25 → ℝ)

/-- The amplification field from the enclosures of the energy and dual Gram matrices. -/
theorem amplification_of_enclosures {N P : ℕ} (hN : 2 * M + 3 + 3 < 2 * N)
    (hLP : 2 * L + 1 ≤ P) {E₀ Q₀ : Matrix (Fin 25) (Fin 25) ℝ} {εE εQ gE : ℝ}
    (hEsymm : E₀.IsSymm)
    (hE : ∀ a b, |σ a * σ b * (4 * Real.pi * frozenCandidate.scale ^ 3 *
      ((B a).gradientNodeSum (B b) N P + Frozen.energyWeight * (B a).massNodeSum (B b) N P)) -
        E₀ a b| ≤ εE)
    (hQ : ∀ a b, |(∫ x, ⟪oddDualField a x, oddDualField b x⟫) - Q₀ a b| ≤ εQ) (hgE : 0 ≤ gE)
    (hcert : ∀ v : Fin 25 → ℝ, 0 ≤ ∑ i, ∑ j, (gE * (E₀ + ((25 : ℕ) * εE : ℝ) • 1) i j -
      ((E₀ + ((25 : ℕ) * εE : ℝ) • 1) * (Q₀ + ((25 : ℕ) * εQ : ℝ) • 1) *
        (E₀ + ((25 : ℕ) * εE : ℝ) • 1)) i j) * v i * v j)
    (htG : 1 + √(gE * (Frozen.energyWeight : ℝ)⁻¹) ≤ Frozen.tGMax)
    (h : oddTests.weighted Frozen.energyWeight) :
    ‖h + reconstruction (determinantField B hB σ) (oddCoordinates oddTests energyWeight_pos h)‖ ≤
      Frozen.tGMax * ‖h‖ :=
  have hP : 0 < P := by omega
  Determinant.tG_le_odd oddTests energyWeight_pos B (scale_pos_of_eq B hB)
    (fun j ↦ velocityH1_mem_oddTests (B j) (scale_pos_of_eq B hB j)) σ oddDualField
    memLp_oddDualField hB hN hLP hEsymm hE hQ hgE hcert htG h

/-- The determinant field from the enclosure of the coordinate matrix and a passing
`detSignCheck`. -/
theorem det_neg_of_enclosures {X₀ Lf U Pf : Fin 25 → Fin 25 → ℤ} {a b c' : ℕ} {f p ε : ℚ}
    (hcheck : CAS.Numerics.detSignCheck X₀ Lf U Pf a b c' f p ε = true)
    (hΛ : ∀ i j, |σ j * (∫ x, ⟪oddDualField i x, (B j).cartesianVelocity x⟫) +
      (if i = j then 1 else 0) - (X₀ i j : ℝ) / 2 ^ a| ≤ ε) :
    (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField memLp_oddDualField
      (determinantField B hB σ)).det < 0 :=
  Determinant.det_neg_odd oddTests energyWeight_pos B (scale_pos_of_eq B hB)
    (fun j ↦ velocityH1_mem_oddTests (B j) (scale_pos_of_eq B hB j)) σ oddDualField
    memLp_oddDualField hcheck hΛ

/-- The positive determinant from the enclosure of the negated coordinate matrix `-(1 + Λ)` and a
passing `detSignCheck`. -/
theorem det_pos_of_enclosures {X₀ Lf U Pf : Fin 25 → Fin 25 → ℤ} {a b c' : ℕ} {f p ε : ℚ}
    (hcheck : CAS.Numerics.detSignCheck X₀ Lf U Pf a b c' f p ε = true)
    (hΛ : ∀ i j, |-(σ j * (∫ x, ⟪oddDualField i x, (B j).cartesianVelocity x⟫) +
      (if i = j then 1 else 0)) - (X₀ i j : ℝ) / 2 ^ a| ≤ ε) :
    0 < (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField
      memLp_oddDualField (determinantField B hB σ)).det := by
  have h := CAS.Numerics.det_neg_of_detSignCheck hcheck
    (-(1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField memLp_oddDualField
      (determinantField B hB σ))) fun i j ↦ by
    have h := hΛ i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply,
      Determinant.coordinateMatrix, Matrix.of_apply, determinantField,
      Determinant.coordinate_oddField]
    rwa [add_comm (if i = j then (1 : ℝ) else 0)]
  rw [Matrix.det_neg, Fintype.card_fin] at h
  norm_num at h
  exact h

end NavierStokes.Nonuniqueness.Eigenvalue
