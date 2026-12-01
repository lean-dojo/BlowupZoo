/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallDerivs
public import NavierStokes.Nonuniqueness.Ball.QGram.QFrameDerivs
public import NavierStokes.Nonuniqueness.Ball.QGram.GramAmplitude
public import NavierStokes.Nonuniqueness.Correction.Certificates
public import NavierStokes.Nonuniqueness.Profile.CompensationSymmetry
public import PDE.CoordinateSystems.Spherical.Symmetry

/-!
# The ball energy of the compensated even fields less the intermediate fields

For the compensated even field `q_a = Q ψ̄_a` and the intermediate field `P_a`, the energy
`∫_{B(0,32)} ‖q_a - P_a‖²` is `2π ∫₀³² f_a` for the smooth radial function

`f_a = r² ∫₀^π ∑ᵢ (Q c)ᵢ² sin θ - 2σ ∑ᵢ ∑_l R_{a,i,l}(r) ∫₀^π (Q c)ᵢ Θ_{i,l} sin θ + σ² f_PP,a`

(`evenTableRadial`): the Gram integrand of `Q ψ̄_a` with itself (`gramRadialFunction`), the
radial factors `R_{a,i,l}` of the intermediate table against the angular pairings of the rows of
`Q c` (`evenQRow`), and the squared table field `interPPRadial`. On `(0, 32)` it is
`r² ∫₀^π ‖q_a - P_a‖² (point r θ 0) sin θ` (`sq_mul_integral_evenTable_eq`): the frame
components of `q_a` are the rows of `Q c` and those of `P_a` the table components, and the
energy density of `q_a - P_a` is invariant under the rotations about the axis
(`isInvariantUnderAxisRotation_evenTable`). The function is smooth
(`contDiff_evenTableRadial`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Set Metric Real Finset PDE.Analysis PDE.CoordinateSystems
open PDE.CoordinateSystems.Spherical NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace ContDiff

/-! ### Rotations about the axis -/

/-- Off the axis an axisymmetric field commutes with the rotations about the axis. -/
theorem axisymmetricField_axisRotation (f : ℝ → ℝ → Fin 3 → ℝ) (φ : ℝ) {x : ℝ^3}
    (hx : x ∉ symmetryAxis) :
    axisymmetricField f (axisRotation φ x) = axisRotation φ (axisymmetricField f x) := by
  have hp : polarAngle (axisRotation φ x) = polarAngle x := polarAngle_axisRotation φ x
  have hn : ‖axisRotation φ x‖ = ‖x‖ := by
    rw [← axialRotation_apply, LinearIsometryEquiv.norm_map]
  have hframe (k : Fin 3) := frame_azimuthalAngle_axialRotation (polarAngle x) φ hx k
  simp only [axialRotation_apply] at hframe
  simp only [axisymmetricField, hp, hn, frameVector, Fintype.linearCombination_apply, hframe]
  rw [← coe_axialRotation, map_sum]
  simp only [map_smul]

/-- The energy density of the difference of two fields that commute with the rotations off the
axis is invariant under them. -/
theorem isInvariantUnderAxisRotation_normSq_sub {u v : ℝ^3 → ℝ^3}
    (hu : ∀ φ x, x ∉ symmetryAxis → u (axisRotation φ x) = axisRotation φ (u x))
    (hv : ∀ φ x, x ∉ symmetryAxis → v (axisRotation φ x) = axisRotation φ (v x)) :
    IsInvariantUnderAxisRotation fun x ↦ ‖u x - v x‖ ^ 2 := by
  intro φ x
  by_cases hx : x ∈ symmetryAxis
  · simp only [axisRotation_of_mem_symmetryAxis hx]
  · simp only [hu φ x hx, hv φ x hx]
    rw [← coe_axialRotation, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The weights `σ c_{m a}` of the even approximate eigenfunction `a`. -/
abbrev evenW (a : Fin 19) : Fin 1257 → ℝ :=
  fun m ↦ eigenvectorNormalization * evenEigenvectors m a

/-- Away from the symmetry axis, the compensated even eigenfunction commutes with rotations about
that axis. -/
theorem evenCompensatedEigenfunction_axisRotation (a : Fin 19) (φ : ℝ) {x : ℝ^3}
    (hx : x ∉ symmetryAxis) :
    evenCompensatedEigenfunction a (axisRotation φ x) =
      axisRotation φ (evenCompensatedEigenfunction a x) := by
  have hψ := isEquivariantUnderAxisRotation_combination (fun m ↦ (evenMode m).kind)
    (fun m ↦ (evenMode m).degree) evenRoot (evenW a) φ x
  have h := publishedCompensation.cartesianOperator_axialRotation φ hx
    (axisRotation φ (evenApproximateEigenfunction a x))
  have hinv : (axialRotation φ).symm (axisRotation φ (evenApproximateEigenfunction a x)) =
      evenApproximateEigenfunction a x := by
    rw [← coe_axialRotation, LinearIsometryEquiv.symm_apply_apply]
  rw [hinv, axialRotation_apply, axialRotation_apply] at h
  have hψ' : evenApproximateEigenfunction a (axisRotation φ x) =
      axisRotation φ (evenApproximateEigenfunction a x) := by
    unfold evenApproximateEigenfunction evenBasisCombination evenBasisFunction
    exact hψ
  rw [evenCompensatedEigenfunction_apply, evenCompensatedEigenfunction_apply, hψ', h]

/-- Away from the symmetry axis, the intermediate field commutes with axis rotations. -/
theorem intermediateField_axisRotation (a : Fin 19) (φ : ℝ) {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    intermediateField a (axisRotation φ x) = axisRotation φ (intermediateField a x) := by
  simp only [intermediateField, Pi.smul_apply, tableField, compactifiedFrameField]
  rw [axisymmetricField_axisRotation _ φ hx, ← coe_axialRotation, map_smul]

/-- **The energy density of `q_a - P_a` is invariant under the rotations about the axis.** -/
theorem isInvariantUnderAxisRotation_evenTable (a : Fin 19) :
    IsInvariantUnderAxisRotation fun x ↦
      ‖evenCompensatedEigenfunction a x - intermediateField a x‖ ^ 2 :=
  isInvariantUnderAxisRotation_normSq_sub (fun φ _ hx ↦
    evenCompensatedEigenfunction_axisRotation a φ hx)
    fun φ _ hx ↦ intermediateField_axisRotation a φ hx

/-- The squared difference between a compensated even eigenfunction and its intermediate field is
integrable on every centered ball. -/
theorem integrableOn_evenTable (a : Fin 19) (R : ℝ) :
    IntegrableOn (fun x ↦ ‖evenCompensatedEigenfunction a x - intermediateField a x‖ ^ 2)
      (ball 0 R) := by
  have h := (memLp_evenCompensatedEigenfunction a 2).sub (memLp_two_intermediateField a)
  exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).integrableOn

/-! ### The meridian -/

/-- Row `i` of `Q c` for the even approximate eigenfunction `a`, with the matrix without the
cutoff. -/
def evenQRow (a : Fin 19) (r θ : ℝ) (i : Fin 3) : ℝ :=
  ∑ j, gramMatrix publishedCompensation r θ i j * evenCombinationFrame (evenW a) evenRoot r θ j

/-- Each angular frame component of the compensated even eigenfunction is continuous for fixed
radius. -/
theorem continuous_evenQRow (a : Fin 19) (r : ℝ) (i : Fin 3) :
    Continuous fun θ ↦ evenQRow a r θ i := by
  have e : (fun θ ↦ evenQRow a r θ i) = fun θ ↦ ∑ p, gramRadialTerm publishedCompensation
      (fun m ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) evenRoot (evenW a) i p r *
        gramAngularTerm (fun m ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) i p θ :=
    funext fun θ ↦ sum_gramMatrix_mul_combinationFrame publishedCompensation _ _ _ _ i r θ
  rw [e]
  exact continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_gramAngularTerm _ _ _ p)

/-- At positive radius at most 32 and interior polar angle, the compensated eigenfunction is
reconstructed from its frame row. -/
theorem evenCompensatedEigenfunction_point (a : Fin 19) {r : ℝ} (hr : 0 < r) (hr32 : r ≤ 32)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    evenCompensatedEigenfunction a (point r θ 0) = frameVector θ 0 (evenQRow a r θ) := by
  have h := combination_point_eq_frame basisParameters_evenRoot (evenW a) hr.ne' θ
  have hψ : evenApproximateEigenfunction a (point r θ 0) =
      ∑ j, evenCombinationFrame (evenW a) evenRoot r θ j • frame θ 0 j := by
    unfold evenApproximateEigenfunction evenBasisCombination evenBasisFunction
    exact h
  rw [evenCompensatedEigenfunction_apply, hψ, cartesianOperator_point_frame publishedCompensation
    hr hθ, frameVector, Fintype.linearCombination_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [evenQRow, sphericalMatrix_eq_gramMatrix publishedCompensation hr32]

/-- The frame components `cos² β / sin β · T_i(β, θ)` of the table field, `β = arctan (r / 22)`,
as a continuous function of `θ`. -/
def interFrame (a : Fin 19) (r θ : ℝ) (i : Fin 3) : ℝ :=
  cos (arctan (r / 22)) ^ 2 / sin (arctan (r / 22)) *
    (intermediateTables a i).eval (arctan (r / 22)) θ

/-- Each intermediate frame component is continuous in the polar angle for fixed radius. -/
theorem continuous_interFrame (a : Fin 19) (r : ℝ) (i : Fin 3) :
    Continuous fun θ ↦ interFrame a r θ i := by
  have e : (fun θ ↦ interFrame a r θ i) = fun θ ↦
      cos (arctan (r / 22)) ^ 2 / sin (arctan (r / 22)) *
        ∑ l ∈ range 150, trigTermsEval (interTerms a i l) (arctan (r / 22)) * thetaMode i l θ :=
    funext fun θ ↦ by rw [interFrame, eval_intermediateTables_eq_sum]
  rw [e]
  exact continuous_const.mul (continuous_finsetSum _ fun l _ ↦
    continuous_const.mul (continuous_thetaMode i l))

/-- Multiplication by `r²` expresses each intermediate frame component as the 150-term
radial-factor/angular-mode expansion. -/
theorem sq_mul_interFrame (a : Fin 19) {r : ℝ} (hr : 0 < r) (θ : ℝ) (i : Fin 3) :
    r ^ 2 * interFrame a r θ i = ∑ l ∈ range 150, interRadialFactor a i l r * thetaMode i l θ := by
  rw [interFrame, ← mul_assoc, sq_mul_cos_sq_div_sin hr, eval_intermediateTables_eq_sum, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [interRadialFactor_eq]
  ring

/-- Inside the radius-32 ball away from the coordinate boundaries, the squared field error is the
sum of the three squared normalized frame errors. -/
theorem norm_sq_evenTable_point (a : Fin 19) {r : ℝ} (hr : 0 < r) (hr32 : r ≤ 32) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    ‖evenCompensatedEigenfunction a (point r θ 0) - intermediateField a (point r θ 0)‖ ^ 2 =
      ∑ i, (evenQRow a r θ i - eigenvectorNormalization * interFrame a r θ i) ^ 2 := by
  have hP : intermediateField a (point r θ 0) =
      frameVector θ 0 (fun i ↦ eigenvectorNormalization * interFrame a r θ i) := by
    have hT := frameVector_inner_frame θ 0 (tableField 22 (intermediateTables a) (point r θ 0))
    have e : (fun k ↦ ⟪frame θ 0 k, tableField 22 (intermediateTables a) (point r θ 0)⟫) =
        fun k ↦ interFrame a r θ k := funext fun k ↦ inner_frame_tableField_eq a k hr hθ
    rw [e] at hT
    rw [intermediateField, Pi.smul_apply, ← hT, ← map_smul]
    rfl
  rw [evenCompensatedEigenfunction_point a hr hr32 hθ, hP, ← map_sub, norm_sq_frameVector]
  rfl

/-- The smooth radial function of the energy of `q_a - P_a`. -/
def evenTableRadial (a : Fin 19) (r : ℝ) : ℝ :=
  gramRadialFunction publishedCompensation (evenCombinationFrame (evenW a) evenRoot)
      (evenCombinationFrame (evenW a) evenRoot) r -
    2 * eigenvectorNormalization * (∑ i : Fin 3, ∑ l ∈ range 150, interRadialFactor a i l r *
      (∫ θ in (0 : ℝ)..π, evenQRow a r θ i * thetaMode i l θ * sin θ)) +
    eigenvectorNormalization ^ 2 * interPPRadial a r

/-- **The radial function on the meridian.** -/
theorem sq_mul_integral_evenTable_eq (a : Fin 19) {r : ℝ} (hr : r ∈ Set.Ioo 0 32) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π, ‖evenCompensatedEigenfunction a (point r θ 0) -
        intermediateField a (point r θ 0)‖ ^ 2 * sin θ = evenTableRadial a r := by
  set σ := eigenvectorNormalization with hσ
  have hq := continuous_evenQRow a r
  have hg := continuous_interFrame a r
  rw [intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ by
    rw [norm_sq_evenTable_point a hr.1 hr.2.le hθ, ← hσ]]
  have hsplit : ∀ θ, (∑ i, (evenQRow a r θ i - σ * interFrame a r θ i) ^ 2) * sin θ =
      (∑ i, evenQRow a r θ i * evenQRow a r θ i) * sin θ -
        2 * σ * ∑ i : Fin 3, evenQRow a r θ i * interFrame a r θ i * sin θ +
        σ ^ 2 * ((∑ i, interFrame a r θ i ^ 2) * sin θ) := by
    intro θ
    rw [sum_mul, sum_mul, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [hsplit]
  have c1 : Continuous fun θ ↦ (∑ i, evenQRow a r θ i * evenQRow a r θ i) * sin θ :=
    (continuous_finsetSum _ fun i _ ↦ (hq i).mul (hq i)).mul continuous_sin
  have c2 : Continuous fun θ ↦
      2 * σ * ∑ i : Fin 3, evenQRow a r θ i * interFrame a r θ i * sin θ :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ((hq i).mul (hg i)).mul continuous_sin)
  have c3 : Continuous fun θ ↦ σ ^ 2 * ((∑ i, interFrame a r θ i ^ 2) * sin θ) :=
    continuous_const.mul ((continuous_finsetSum _ fun i _ ↦ (hg i).pow 2).mul continuous_sin)
  have c12 : Continuous fun θ ↦ (∑ i, evenQRow a r θ i * evenQRow a r θ i) * sin θ -
      2 * σ * ∑ i : Fin 3, evenQRow a r θ i * interFrame a r θ i * sin θ := c1.sub c2
  rw [intervalIntegral.integral_add (c12.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ ↦ (show Continuous fun θ ↦
      evenQRow a r θ i * interFrame a r θ i * sin θ from
        ((hq i).mul (hg i)).mul continuous_sin).intervalIntegrable _ _]
  have hPP : r ^ 2 * ∫ θ in (0 : ℝ)..π, (∑ i, interFrame a r θ i ^ 2) * sin θ =
      interPPRadial a r := by
    rw [← sq_mul_integral_tableField_sq_eq a hr.1]
    congr 1
    refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
    simp only [inner_frame_tableField_eq a _ hr.1 hθ, interFrame]
  have hqP (i : Fin 3) : r ^ 2 * ∫ θ in (0 : ℝ)..π, evenQRow a r θ i * interFrame a r θ i * sin θ =
      ∑ l ∈ range 150, interRadialFactor a i l r *
        ∫ θ in (0 : ℝ)..π, evenQRow a r θ i * thetaMode i l θ * sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    have e : ∀ θ, r ^ 2 * (evenQRow a r θ i * interFrame a r θ i * sin θ) =
        ∑ l ∈ range 150, interRadialFactor a i l r *
          (evenQRow a r θ i * thetaMode i l θ * sin θ) := by
      intro θ
      rw [show r ^ 2 * (evenQRow a r θ i * interFrame a r θ i * sin θ) =
        evenQRow a r θ i * (r ^ 2 * interFrame a r θ i) * sin θ by ring,
        sq_mul_interFrame a hr.1, mul_sum, sum_mul]
      exact sum_congr rfl fun l _ ↦ by ring
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun l _ ↦ (show Continuous fun θ ↦
      interRadialFactor a i l r * (evenQRow a r θ i * thetaMode i l θ * sin θ) from
        continuous_const.mul (((hq i).mul (continuous_thetaMode i l)).mul
          continuous_sin)).intervalIntegrable _ _]
    exact sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _
  unfold evenTableRadial
  rw [← hPP, show gramRadialFunction publishedCompensation (evenCombinationFrame (evenW a) evenRoot)
      (evenCombinationFrame (evenW a) evenRoot) r = r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, evenQRow a r θ i * evenQRow a r θ i) * sin θ from rfl]
  simp only [← hqP]
  rw [← Finset.mul_sum, ← hσ]
  ring

/-- The sine-weighted angular pairing of a compensated frame component with an intermediate angular
mode is smooth in radius. -/
theorem contDiff_evenQPairing (a : Fin 19) (i : Fin 3) (l : ℕ) :
    ContDiff ℝ ∞ fun r ↦ ∫ θ in (0 : ℝ)..π, evenQRow a r θ i * thetaMode i l θ * sin θ :=
  contDiff_frameAngularPairing publishedCompensation (fun m ↦ (evenMode m).kind)
    (fun m ↦ (evenMode m).degree) evenRoot (evenW a) i (continuous_thetaMode i l)

/-- **The radial function is smooth.** -/
theorem contDiff_evenTableRadial (a : Fin 19) : ContDiff ℝ ∞ (evenTableRadial a) :=
  ((contDiff_gramRadialFunction_evenCombination _ _ _ _).sub (contDiff_const.mul
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun l _ ↦
      (contDiff_interRadialFactor a i l).mul (contDiff_evenQPairing a i l)))).add
    (contDiff_const.mul (contDiff_interPPRadial a))

end NavierStokes.Nonuniqueness.FiniteRank
