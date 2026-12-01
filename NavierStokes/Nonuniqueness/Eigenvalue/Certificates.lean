/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Perturbation

/-!
# The certificates of the unstable eigenvalue

`EigenvalueCertificates B σ` collects the statements that the certificate packages provide for
the determinant route on the odd sector, for a family `B` of 25 odd finite-rank fields and
weights `σ` (for Hou, Wang and Yang `σⱼ = λ̄ⱼ^(-1/2)` for the Lean fields `Fⱼ`):

* the odd capture certificates of the ball (`OddCaptureCertificate`);
* the fluid compensation inequality `⟨(∇Ū + Q) v, v⟩ ≥ -η₁ ‖v‖²` off the origin, with
  `η₁ = 199/1000`;
* a split of the exact correction into an `H¹` part in the ball of radii `r₀`, `r₁` and a
  finite-rank part with the certified map bounds (`IsExactCorrectionSplit`);
* the scale of the odd fields, equal to that of the frozen candidate;
* the three determinant certificates for the fields `φ⁰ⱼ = σⱼ Fⱼ` and the coordinates
  `ℓⱼ = μⱼ^(-1/2) ∫ ⟪Q ψ̄ⱼ, ·⟫`, with `μⱼ` the eigenvalues of the finite-rank term of the odd
  capture estimate, on the odd energy space: the amplification bound
  `‖h + Φ ℓ h‖ ≤ t_G ‖h‖` with `t_G = 1200`, the residual bound `‖L Φ ℓ h - ℓ†ℓ h‖ ≤ δ ‖h‖`
  with `δ = 1/100` in the form of the `L²` representers `∑ⱼ (ℓ h)ⱼ (Sⱼ - gⱼ)` of the strong
  residuals `Sⱼ` of the fields (for some multiple of the stored pressures) and the dual fields
  `gⱼ`, and `det (1 + Λ) < 0` for `Λᵢⱼ = ℓᵢ(φ⁰ⱼ)`.

These are the conclusions of the instance of `OddCaptureCertificate` (the hypothesis of
`odd_capture_of_certificates`), of the fluid compensation certificate, of
`exists_isExactCorrectionSplit_of_certificates` with the finite-rank map norms, and of
`Determinant.tG_le_odd`, `Determinant.residual_le_split_trace` and `Determinant.det_neg_odd` for
the frozen odd fields.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
  NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace

namespace NavierStokes.Nonuniqueness

open NavierStokes.Selfsimilar Eigenvalue

set_option linter.missingDocs true

/-- **The certificates of the unstable eigenvalue** for a family `B` of 25 odd finite-rank
fields with weights `σ`: the odd capture certificates, the fluid compensation inequality, a split
of the exact correction, the scale of the fields, and the amplification, residual and
determinant certificates of the determinant route on the odd energy space for the fields
`φ⁰ⱼ = σⱼ Fⱼ`. -/
class EigenvalueCertificates {M L : ℕ} (B : Fin 25 → OddCoefficients M L) (σ : Fin 25 → ℝ) :
    Prop where
  /-- The finite certificates of the odd capture estimate on the ball. -/
  odd_capture : OddCaptureCertificate
  /-- The fluid compensation inequality `⟨(∇Ū + Q) v, v⟩ ≥ -η₁ ‖v‖²` off the origin. -/
  fluid_compensation : ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3, -(199 / 1000 : ℝ) * ‖v‖ ^ 2 ≤
    ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
      publishedCompensation.cartesianOperator x v, v⟫
  /-- A split of the exact correction with the radii and the finite-rank map bounds. -/
  exact_split : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂
  /-- The odd fields have the scale of the frozen candidate. -/
  scale_eq : ∀ j, (B j).scale = frozenCandidate.scale
  /-- The amplification bound `‖h + Φ ℓ h‖ ≤ t_G ‖h‖`, `t_G = 1200`. -/
  amplification : ∀ h : oddTests.weighted Frozen.energyWeight,
    ‖h + reconstruction (determinantField B scale_eq σ)
      (oddCoordinates oddTests energyWeight_pos h)‖ ≤ Frozen.tGMax * ‖h‖
  /-- The residual bound `‖L Φ ℓ h - ℓ†ℓ h‖ ≤ δ ‖h‖`, `δ = 1/100`, in the form of the `L²`
  representers: with the strong residuals `Sⱼ` of the fields (for some multiple `p` of the stored
  pressures) and the dual fields `gⱼ`, the pairing with `∑ⱼ (ℓ h)ⱼ (Sⱼ - gⱼ)` has norm at most
  `δ ‖h‖` on the odd energy space. -/
  residual : ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
    |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
        (massField (determinantResidual B σ p j) (memLp_determinantResidual B scale_eq σ p j) -
          massField (oddDualField j) (memLp_oddDualField j)),
      oddTests.weightedMass energyWeight_pos x⟫| ≤ Frozen.detResidualMax * ‖h‖ * ‖x‖
  /-- The determinant `det (1 + Λ) < 0` for `Λᵢⱼ = ℓᵢ(φ⁰ⱼ)`, written `¬ 0 ≤ det (1 + Λ)`: the kernel
  puts the type of each field in weak head normal form, which for `<` on `ℝ` does not finish here
  once every body is visible, as in leanchecker's replay; `¬` gives a function type at once. -/
  det_neg : ¬ 0 ≤ (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField
    memLp_oddDualField (determinantField B scale_eq σ)).det

end NavierStokes.Nonuniqueness
