/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.OddCaptureCertificate
public import NavierStokes.Nonuniqueness.Determinant.Instance
public import PDE.Fluid.NavierStokes.Stationary.TestFieldRepresentative

/-!
# The coordinates of the determinant route on the odd sector

As for Hou, Wang and Yang, the captured odd directions are compensated approximate eigenfunctions
`Q ψ̄ⱼ`, here `j < 25`, supported in `B(0, 32)`. The coordinate functionals of the determinant route
are `ℓⱼ h = κⱼ ∫ ⟪Q ψ̄ⱼ, h⟫` with `κⱼ = μⱼ^(-1/2)` for the eigenvalues `μⱼ` of the finite-rank
term of the odd capture estimate (`oddCaptureEigenvalue`), the `L²` pairings with the dual
fields `gⱼ = κⱼ 1_{B(0,32)} Q ψ̄ⱼ` (`oddDualField`, the `ballDual` fields of the determinant
reductions). On the weighted energy space of any dilation test space they form the coordinate
map `oddCoordinates`; `‖ℓ h‖²` dominates the finite-rank term `∑ⱼ (∫ ⟪Q ψ̄ⱼ, h⟫)² / μⱼ` of the
capture estimate (`sum_sq_div_le_norm_oddCoordinates_weightedPoint_sq`), and it is bounded by
a multiple of the `L²` form (`norm_oddCoordinates_sq_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
open scoped ENNReal Sobolev RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar NavierStokes.Stationary

set_option linter.missingDocs true

/-! ### The dual fields -/

/-- The weights `κⱼ = μⱼ^(-1/2)` of the coordinates, with `μⱼ = oddCaptureEigenvalue j` the
eigenvalues of the finite-rank term of the odd capture estimate. The capture hypothesis of the
determinant criterion needs `κⱼ² ≥ 1/μⱼ`. Since `μⱼ = (1 - 2⁻¹²) λ̄ⱼ`, these weights are
`(1 - 2⁻¹²)^(-1/2) λ̄ⱼ^(-1/2)`. -/
def oddDualWeight (j : Fin 25) : ℝ :=
  (√(oddCaptureEigenvalue j))⁻¹

/-- The squared weight dominates the reciprocal capture eigenvalue (with equality when the
eigenvalue is positive). -/
theorem inv_le_oddDualWeight_sq (j : Fin 25) :
    (oddCaptureEigenvalue j)⁻¹ ≤ oddDualWeight j ^ 2 := by
  rcases le_or_gt (oddCaptureEigenvalue j) 0 with hle | hpos
  · exact (inv_nonpos.mpr hle).trans (sq_nonneg _)
  · rw [oddDualWeight, inv_pow, Real.sq_sqrt hpos.le]

/-- The dual fields `gⱼ = κⱼ 1_{B(0,32)} Q ψ̄ⱼ`. -/
def oddDualField : Fin 25 → ℝ^3 → ℝ^3 :=
  Determinant.ballDual 32 oddDualWeight
      (Determinant.compensatedOddEigenfunction publishedCompensation)

/-- The dual fields are square integrable. -/
theorem memLp_oddDualField (j : Fin 25) : MemLp (oddDualField j) 2 volume :=
  Determinant.memLp_ballDual oddDualWeight
    (Determinant.memLp_compensatedOddEigenfunction publishedCompensation) j

/-! ### The coordinate map -/

variable (T : DilationTestSpace 3) {c : ℝ} (hc : 0 < c)

/-- The coordinate map `h ↦ (κⱼ ∫ ⟪Q ψ̄ⱼ, h⟫)ⱼ` on the weighted energy space. -/
def oddCoordinates : T.weighted c →L[ℝ] EuclideanSpace ℝ (Fin 25) :=
  coordinateMap (Determinant.coordinate T hc oddDualField memLp_oddDualField)

/-- The `j`-th coordinate is the `L²` pairing of the dual field `gⱼ` with the weighted mass
representative of the input. -/
theorem oddCoordinates_apply (h : T.weighted c) (j : Fin 25) :
    oddCoordinates T hc h j =
      ⟪massField (oddDualField j) (memLp_oddDualField j), T.weightedMass hc h⟫ :=
  rfl

/-- The constant of the `L²` bound of the coordinates. -/
def oddCoordinateBound : ℝ :=
  ∑ j, ‖massField (oddDualField j) (memLp_oddDualField j)‖ ^ 2

/-- The coordinates are bounded by the `L²` form: `‖ℓ h‖² ≤ (∑ⱼ ‖gⱼ‖²) J h h`. -/
theorem norm_oddCoordinates_sq_le (h : T.weighted c) :
    ‖oddCoordinates T hc h‖ ^ 2 ≤ oddCoordinateBound * T.weightedL2Form hc h h := by
  have hJ : T.weightedL2Form hc h h = ‖T.weightedMass hc h‖ ^ 2 := by
    rw [DilationTestSpace.weightedL2Form_apply, massPairing_self_eq_norm_sq]
    rfl
  rw [hJ, EuclideanSpace.norm_sq_eq, oddCoordinateBound, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Real.norm_eq_abs, oddCoordinates_apply, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- On a test field the coordinates are the weighted captured pairings on `B(0, 32)`. -/
theorem oddCoordinates_weightedPoint (φ : T.carrier) (j : Fin 25) :
    oddCoordinates T hc (T.weightedPoint hc φ) j =
      oddDualWeight j * ∫ x in ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation j x, (φ : ℝ^3 → ℝ^3) x⟫ := by
  have hφ := T.contDiff φ φ.2
  have hφc := T.hasCompactSupport φ φ.2
  rw [oddCoordinates_apply, DilationTestSpace.weightedPoint, T.weightedMass_weightedEquiv,
    DilationTestSpace.coe_point, DilationTestSpace.toH1,
    inner_massField_massCLM (memLp_oddDualField j) _ (hφ.continuous.memLp_of_hasCompactSupport hφc)
      (representative_testFieldH1_ae hφ hφc), oddDualField,
    Determinant.integral_inner_ballDual_left]

/-- On a test field the squared length of the coordinates dominates the finite-rank term
`∑ⱼ (∫ ⟪Q ψ̄ⱼ, φ⟫)² / μⱼ` of the odd capture estimate. -/
theorem sum_sq_div_le_norm_oddCoordinates_weightedPoint_sq (φ : T.carrier) :
    ∑ j : Fin 25, (∫ x in ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation j x,
            (φ : ℝ^3 → ℝ^3) x⟫) ^ 2 /
          oddCaptureEigenvalue j ≤
      ‖oddCoordinates T hc (T.weightedPoint hc φ)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, oddCoordinates_weightedPoint, mul_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_le_oddDualWeight_sq j) (sq_nonneg _)

/-- **The residual functional of the reconstruction.** If the operator applied to each field
`φⱼ` is the `L²` pairing with `Rⱼ`, then `L (Φ q) - ℓ† q` is the `L²` pairing with
`∑ⱼ qⱼ (Rⱼ - gⱼ)`, with the dual fields `gⱼ`. -/
theorem apply_reconstruction_sub_coordTranspose {D : Submodule ℝ (T.weighted c)}
    (Lop : D →ₗ[ℝ] StrongDual ℝ (T.weighted c)) (φ : Fin 25 → T.weighted c)
    (hφ : ∀ j, φ j ∈ D) (R : Fin 25 → ℝ^3 → ℝ^3) (hR : ∀ j, MemLp (R j) 2 volume)
    (hstrong : ∀ j x, Lop ⟨φ j, hφ j⟩ x = ⟪massField (R j) (hR j), T.weightedMass hc x⟫)
    (q : EuclideanSpace ℝ (Fin 25)) (x : T.weighted c) :
    Lop ⟨reconstruction φ q, reconstruction_mem hφ q⟩ x -
        coordTranspose (oddCoordinates T hc) q x =
      ⟪∑ j, q j • (massField (R j) (hR j) - massField (oddDualField j) (memLp_oddDualField j)),
        T.weightedMass hc x⟫ := by
  have hsum : (⟨reconstruction φ q, reconstruction_mem hφ q⟩ : D) =
      ∑ j, q j • (⟨φ j, hφ j⟩ : D) := by
    ext1
    simp [reconstruction_apply]
  rw [hsum, map_sum, coordTranspose_apply, sum_inner]
  simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    hstrong, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  rw [PiLp.inner_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [oddCoordinates_apply, RCLike.inner_apply, conj_trivial]
  ring

end NavierStokes.Nonuniqueness.Eigenvalue
