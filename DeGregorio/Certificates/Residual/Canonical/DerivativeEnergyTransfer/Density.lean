/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.DerivativeEnergyTransfer.Factors
public import DeGregorio.Certificates.Residual.Convolution.ResidualVariation

/-!
# A square majorant for the derivative transfer

Both the profile and the transport vanish at zero. Dividing their difference
formula by `x` therefore leaves bounded factors. The only unbounded factors
are the second velocity derivatives, whose squared integrals are controlled
by the Hilbert isometry.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles Approximation
open GlobalReplay (slopeError slopeError_pos)
open scoped Topology

namespace DeGregorio.Certificates.Residual

local notation "H₀" => HermiteData.assembledEvaluator (referenceInput exactSlopes) referenceMesh
local notation "Hc" =>
  HermiteData.assembledEvaluator (referenceInput GlobalReplay.candidateSlopes) referenceMesh
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "uc" => interpolatedVelocity GlobalReplay.candidateSlopes
local notation "c₀" => normalization exactSlopes

/-- The candidate residual derivative after cancellation of its mixed products. -/
def candidateResidualDeriv (x : ℝ) : ℝ :=
  deriv (deriv uc) x * Hc x -
    (candidateNormalization * x + uc x) * deriv (deriv Hc) x

/-- On every open panel the candidate formula is the ordinary residual derivative. -/
theorem candidateResidualDeriv_eq_panel (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    candidateResidualDeriv x = deriv (candidatePanelResidual i) x := by
  rw [(Convolution.hasDerivAt_candidatePanelResidual i hx).deriv]
  unfold candidateResidualDeriv
  rw [HermiteData.assembledEvaluator_eq_piece _ _ i (Ioo_subset_Icc_self hx),
    DerivativeEnergyTransfer.assembled_second_eq_panel _ i hx]
  rfl

namespace DerivativeEnergyTransfer

/-- The derivative error after removing its vanishing origin factor. -/
def normalizedError (x : ℝ) : ℝ :=
  (canonicalResidualDeriv x - candidateResidualDeriv x) / x

/-- Every term in the difference contains a certified profile or velocity error. -/
private theorem normalizedError_eq (x : ℝ) :
    normalizedError x =
      velocitySecondDerivativeError x * (H₀ x / x) +
        deriv (deriv uc) x * (assembledError x / x) -
        (((c₀ * x + u₀ x) - (candidateNormalization * x + uc x)) / x) *
          deriv (deriv H₀) x -
        ((candidateNormalization * x + uc x) / x) *
          (deriv (deriv H₀) x - deriv (deriv Hc) x) := by
  unfold normalizedError canonicalResidualDeriv candidateResidualDeriv
    velocitySecondDerivativeError assembledError
  simp only [Pi.sub_apply]
  ring

/-- The derivative error is measurable at knots as well as inside the panels. -/
theorem measurable_derivativeError :
    Measurable (fun x ↦ canonicalResidualDeriv x - candidateResidualDeriv x) := by
  unfold canonicalResidualDeriv candidateResidualDeriv
  have hH₀ := (referenceInput exactSlopes).contDiff_assembledEvaluator referenceMesh
  have hHc := (referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator
    referenceMesh
  have hu₀ := (contDiff_one_interpolatedVelocity exactSlopes).continuous.measurable
  have huc := (contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes).continuous.measurable
  exact (((measurable_deriv _).mul hH₀.continuous.measurable).sub
    (((measurable_const.mul measurable_id).add hu₀).mul (measurable_deriv _))).sub
      (((measurable_deriv _).mul hHc.continuous.measurable).sub
        (((measurable_const.mul measurable_id).add huc).mul (measurable_deriv _)))

/-- The normalized error is measurable even at the totalized exceptional points. -/
theorem measurable_normalizedError : Measurable normalizedError :=
  measurable_derivativeError.div measurable_id

/-- Coarse factors retain the small slope uncertainty throughout the support. -/
private theorem ae_abs_normalizedError_le :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 10),
      |normalizedError x| ≤ 3 * |velocitySecondDerivativeError x| +
        (2 * slopeError) * |deriv (deriv uc) x| + 1000000 * slopeError := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_abs_assembled_second_error_le,
    ae_abs_exact_second_le] with x hx he hc
  have hepos := slopeError_pos
  have hsub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b
  have hfirst : |velocitySecondDerivativeError x * (H₀ x / x)| ≤
      3 * |velocitySecondDerivativeError x| := by
    rw [abs_mul, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (abs_exact_assembled_div_le hx) (abs_nonneg _)
  have hsecond : |deriv (deriv uc) x * (assembledError x / x)| ≤
      (2 * slopeError) * |deriv (deriv uc) x| := by
    rw [abs_mul, mul_comm (2 * slopeError)]
    exact mul_le_mul_of_nonneg_left (OriginTransfer.abs_assembledError_div_le hx)
      (abs_nonneg _)
  have hthird : |(((c₀ * x + u₀ x) - (candidateNormalization * x + uc x)) / x) *
      deriv (deriv H₀) x| ≤ (6 * slopeError) * 4 := by
    rw [abs_mul]
    exact mul_le_mul (abs_transport_error_div_le hx) hc (abs_nonneg _)
      (by positivity)
  have hfourth : |((candidateNormalization * x + uc x) / x) *
      (deriv (deriv H₀) x - deriv (deriv Hc) x)| ≤ 201 * (4800 * slopeError) := by
    rw [abs_mul]
    exact mul_le_mul (abs_candidate_transport_div_le hx) he (abs_nonneg _) (by norm_num)
  rw [normalizedError_eq]
  refine ((hsub _ _).trans (add_le_add ((hsub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hthird))
      hfourth)).trans ?_
  linarith

/-- A measurable square majorant whose nonconstant terms have global L² bounds. -/
def squareMajorant (x : ℝ) : ℝ :=
  27 * velocitySecondDerivativeError x ^ 2 +
    12 * slopeError ^ 2 * deriv (deriv uc) x ^ 2 + 3000000000000 * slopeError ^ 2

/-- Squaring the three-term bound costs a factor of three, with no endpoint pointwise estimate. -/
theorem ae_normalizedError_sq_le :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 10),
      normalizedError x ^ 2 ≤ squareMajorant x := by
  filter_upwards [ae_abs_normalizedError_le] with x hx
  have hepos := slopeError_pos
  have hnonneg : 0 ≤ 3 * |velocitySecondDerivativeError x| +
      (2 * slopeError) * |deriv (deriv uc) x| + 1000000 * slopeError := by positivity
  have hs := (sq_le_sq₀ (abs_nonneg _) hnonneg).mpr hx
  rw [sq_abs] at hs
  unfold squareMajorant
  nlinarith [sq_abs (velocitySecondDerivativeError x), sq_abs (deriv (deriv uc) x),
    sq_nonneg (3 * |velocitySecondDerivativeError x| -
      (2 * slopeError) * |deriv (deriv uc) x|),
    sq_nonneg ((2 * slopeError) * |deriv (deriv uc) x| - 1000000 * slopeError),
    sq_nonneg (1000000 * slopeError - 3 * |velocitySecondDerivativeError x|)]

end DerivativeEnergyTransfer
end DeGregorio.Certificates.Residual
