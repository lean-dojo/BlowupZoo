/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddBallDerivs
public import NavierStokes.Nonuniqueness.Determinant.Instance
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallEnergy

/-!
# The ball energy of the compensated odd fields less the frozen tables

The odd analogue of `NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallEnergy`. For the
compensated odd field `q_a = Q ψ̄_a` (`compensatedOddEigenfunction publishedCompensation a`) and the
frozen table field `T_a = oddTableField 22 (frozenP a) = -σ S_a` (`S_a` the field of the stored
table), the radial density of the energy `∫_{B(0,32)} ‖q_a - T_a‖²` is the smooth function

`f_a = r² ∫₀^π ∑ᵢ (Q c)ᵢ² sin θ + 2σ ∑ᵢ ∑_l R_{a,i,l}(r) ∫₀^π (Q c)ᵢ Θ_{i,l} sin θ + σ² f_PP,a`

(`oddTableRadial`): the Gram integrand of `Q ψ̄_a` with itself, the radial factors `R_{a,i,l}` of
the stored table against the angular pairings of the rows of `Q c`, and the squared stored table
field `oddPPRadial`. On `(0, 32)` it is `r² ∫₀^π ‖q_a - T_a‖² (point r θ 0) sin θ`
(`sq_mul_integral_oddTable_eq`), the energy density is invariant under the rotations about the
axis (`isInvariantUnderAxisRotation_oddTable`), and the function is smooth
(`contDiff_oddTableRadial`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory Set Metric Real Finset PDE.Analysis PDE.CoordinateSystems
open PDE.CoordinateSystems.Spherical NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.FiniteRank (axisymmetricField_axisRotation
  isInvariantUnderAxisRotation_normSq_sub)
open scoped RealInnerProductSpace ContDiff

/-! ### Rotations about the axis -/

/-- The weights `σ c_{m a}` of the odd approximate eigenfunction `a`. -/
abbrev oddW (a : Fin 25) : Fin 1260 → ℝ :=
  fun m ↦ eigenvectorNormalization * oddEigenvectors m a

/-- Away from the symmetry axis, the published compensation preserves the rotational equivariance of
each odd approximate eigenfunction. -/
theorem compensatedOddEigenfunction_axisRotation (a : Fin 25) (φ : ℝ) {x : ℝ^3}
    (hx : x ∉ symmetryAxis) :
    compensatedOddEigenfunction publishedCompensation a (axisRotation φ x) =
      axisRotation φ (compensatedOddEigenfunction publishedCompensation a x) := by
  have hψ := isEquivariantUnderAxisRotation_combination (fun m ↦ (oddMode m).kind)
    (fun m ↦ (oddMode m).degree) oddRoot (oddW a) φ x
  have h := publishedCompensation.cartesianOperator_axialRotation φ hx
    (axisRotation φ (oddApproximateEigenfunction a x))
  have hinv : (axialRotation φ).symm (axisRotation φ (oddApproximateEigenfunction a x)) =
      oddApproximateEigenfunction a x := by
    rw [← coe_axialRotation, LinearIsometryEquiv.symm_apply_apply]
  rw [hinv, axialRotation_apply, axialRotation_apply] at h
  have hψ' : oddApproximateEigenfunction a (axisRotation φ x) =
      axisRotation φ (oddApproximateEigenfunction a x) := by
    unfold oddApproximateEigenfunction oddBasisCombination oddBasisFunction
    exact hψ
  unfold compensatedOddEigenfunction
  rw [hψ', h]

/-- The frozen odd table field commutes with rotations about the axis away from that axis, by its
axisymmetric spherical-frame definition. -/
theorem oddFrozenTable_axisRotation (a : ℕ) (φ : ℝ) {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    oddTableField 22 (frozenP a) (axisRotation φ x) =
      axisRotation φ (oddTableField 22 (frozenP a) x) := by
  simp only [oddTableField, compactifiedFrameField]
  rw [axisymmetricField_axisRotation _ φ hx]

/-- **The energy density of `q_a - T_a` is invariant under the rotations about the axis.** -/
theorem isInvariantUnderAxisRotation_oddTable (a : Fin 25) :
    IsInvariantUnderAxisRotation fun x ↦
      ‖compensatedOddEigenfunction publishedCompensation a x -
          oddTableField 22 (frozenP a) x‖ ^ 2 :=
  isInvariantUnderAxisRotation_normSq_sub (fun φ _ hx ↦
      compensatedOddEigenfunction_axisRotation a φ hx)
    fun φ _ hx ↦ oddFrozenTable_axisRotation a φ hx

/-- The squared difference between a compensated odd field and its frozen table is integrable on the
radius-32 ball, since both fields are square-integrable there. -/
theorem integrableOn_oddTable (a : Fin 25) :
    IntegrableOn (fun x ↦
      ‖compensatedOddEigenfunction publishedCompensation a x - oddTableField 22 (frozenP a) x‖ ^ 2)
      (ball 0 32) := by
  have h := (memLp_compensatedOddEigenfunction publishedCompensation a).sub
    ((memLp_oddTableField_frozenP a).restrict (ball 0 32))
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

/-! ### The meridian -/

/-- Row `i` of `Q c` for the odd approximate eigenfunction `a`, with the matrix without the
cutoff. -/
def oddQRow (a : Fin 25) (r θ : ℝ) (i : Fin 3) : ℝ :=
  ∑ j, gramMatrix publishedCompensation r θ i j * oddCombinationFrame (oddW a) oddRoot r θ j

/-- At fixed radius, each frame row of the compensated odd field is continuous in angle, using its
finite separated radial/angular expansion. -/
theorem continuous_oddQRow (a : Fin 25) (r : ℝ) (i : Fin 3) :
    Continuous fun θ ↦ oddQRow a r θ i := by
  have e : (fun θ ↦ oddQRow a r θ i) = fun θ ↦ ∑ p, gramRadialTerm publishedCompensation
      (fun m ↦ (oddMode m).kind) (fun m ↦ (oddMode m).degree) oddRoot (oddW a) i p r *
        gramAngularTerm (fun m ↦ (oddMode m).kind) (fun m ↦ (oddMode m).degree) i p θ :=
    funext fun θ ↦ sum_gramMatrix_mul_combinationFrame publishedCompensation _ _ _ _ i r θ
  rw [e]
  exact continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_gramAngularTerm _ _ _ p)

/-- At positive radius at most 32 and interior polar angle, the compensated odd eigenfunction has
spherical frame coefficients `oddQRow`, where the published compensation cutoff agrees with the
smooth matrix. -/
theorem compensatedOddEigenfunction_point (a : Fin 25) {r : ℝ} (hr : 0 < r) (hr32 : r ≤ 32)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    compensatedOddEigenfunction publishedCompensation a (point r θ 0) =
        frameVector θ 0 (oddQRow a r θ) := by
  have h := combination_point_eq_frame basisParameters_oddRoot (oddW a) hr.ne' θ
  have hψ : oddApproximateEigenfunction a (point r θ 0) =
      ∑ j, oddCombinationFrame (oddW a) oddRoot r θ j • frame θ 0 j := by
    unfold oddApproximateEigenfunction oddBasisCombination oddBasisFunction
    exact h
  unfold compensatedOddEigenfunction
  rw [hψ, cartesianOperator_point_frame publishedCompensation hr hθ, frameVector,
    Fintype.linearCombination_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [oddQRow, sphericalMatrix_eq_gramMatrix publishedCompensation hr32]

/-- The frame components `cos² β / sin β · P_i(β, θ)` of the stored table field,
`β = arctan (r / 22)`, as a continuous function of `θ`. -/
def oddInterFrame (a : ℕ) (r θ : ℝ) (i : Fin 3) : ℝ :=
  cos (arctan (r / 22)) ^ 2 / sin (arctan (r / 22)) *
    (storedP residualKernel a i).eval (arctan (r / 22)) θ

/-- At fixed radius, the chosen stored-table frame component is continuous in angle, using its
finite angular expansion and fixed compactification factor. -/
theorem continuous_oddInterFrame (a : ℕ) (r : ℝ) (i : Fin 3) :
    Continuous fun θ ↦ oddInterFrame a r θ i := by
  have e : (fun θ ↦ oddInterFrame a r θ i) = fun θ ↦
      cos (arctan (r / 22)) ^ 2 / sin (arctan (r / 22)) *
        ∑ l ∈ range 150, trigTermsEval (oddInterTerms a i l) (arctan (r / 22)) *
          oddThetaMode i l θ :=
    funext fun θ ↦ by rw [oddInterFrame, eval_storedP_eq_sum]
  rw [e]
  exact continuous_const.mul (continuous_finsetSum _ fun l _ ↦
    continuous_const.mul (continuous_oddThetaMode i l))

/-- At positive radius, multiplying a stored-table frame component by `r²` gives the angular sum of
smooth odd radial factors, removing its apparent radial denominator. -/
theorem sq_mul_oddInterFrame (a : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) (i : Fin 3) :
    r ^ 2 * oddInterFrame a r θ i =
      ∑ l ∈ range 150, oddRadialFactor a i l r * oddThetaMode i l θ := by
  rw [oddInterFrame, ← mul_assoc, FiniteRank.sq_mul_cos_sq_div_sin hr, eval_storedP_eq_sum,
    mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [oddRadialFactor_eq]
  ring

/-- On the interior meridian of the radius-32 ball, the field/table squared error is the sum of
squared compensated-frame rows plus the normalized stored-table rows; the plus sign comes from
the negative frozen-table normalization. -/
theorem norm_sq_oddTable_point (a : Fin 25) {r : ℝ} (hr : 0 < r) (hr32 : r ≤ 32) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    ‖compensatedOddEigenfunction publishedCompensation a (point r θ 0) -
        oddTableField 22 (frozenP a) (point r θ 0)‖ ^ 2 =
      ∑ i, (oddQRow a r θ i + eigenvectorNormalization * oddInterFrame a r θ i) ^ 2 := by
  have hP : oddTableField 22 (frozenP a) (point r θ 0) =
      frameVector θ 0 (fun i ↦ -eigenvectorNormalization * oddInterFrame a r θ i) := by
    have hT := frameVector_inner_frame θ 0
      (oddTableField 22 (fun k ↦ storedP residualKernel a k) (point r θ 0))
    have e : (fun k ↦ ⟪frame θ 0 k,
        oddTableField 22 (fun k ↦ storedP residualKernel a k) (point r θ 0)⟫) =
        fun k ↦ oddInterFrame a r θ k := funext fun k ↦ inner_frame_storedTable_eq a k hr hθ
    rw [e] at hT
    rw [show oddTableField 22 (frozenP a) = (-eigenvectorNormalization) •
        oddTableField 22 (fun k ↦ storedP residualKernel a k) from oddTableField_smul 22 _ _,
      Pi.smul_apply,
      ← hT, ← map_smul]
    rfl
  rw [compensatedOddEigenfunction_point a hr hr32 hθ, hP, ← map_sub, norm_sq_frameVector]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- The smooth radial function of the energy of `q_a - T_a`. -/
def oddTableRadial (a : Fin 25) (r : ℝ) : ℝ :=
  gramRadialFunction publishedCompensation (oddCombinationFrame (oddW a) oddRoot)
      (oddCombinationFrame (oddW a) oddRoot) r +
    2 * eigenvectorNormalization * (∑ i : Fin 3, ∑ l ∈ range 150, oddRadialFactor a i l r *
      (∫ θ in (0 : ℝ)..π, oddQRow a r θ i * oddThetaMode i l θ * sin θ)) +
    eigenvectorNormalization ^ 2 * oddPPRadial a r

/-- **The radial function on the meridian.** -/
theorem sq_mul_integral_oddTable_eq (a : Fin 25) {r : ℝ} (hr : r ∈ Set.Ioo 0 32) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π, ‖compensatedOddEigenfunction publishedCompensation a (point r θ 0) -
        oddTableField 22 (frozenP a) (point r θ 0)‖ ^ 2 * sin θ = oddTableRadial a r := by
  set σ := eigenvectorNormalization with hσ
  have hq := continuous_oddQRow a r
  have hg := continuous_oddInterFrame a r
  rw [intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ by
    rw [norm_sq_oddTable_point a hr.1 hr.2.le hθ, ← hσ]]
  have hsplit : ∀ θ, (∑ i, (oddQRow a r θ i + σ * oddInterFrame a r θ i) ^ 2) * sin θ =
      (∑ i, oddQRow a r θ i * oddQRow a r θ i) * sin θ +
        2 * σ * ∑ i : Fin 3, oddQRow a r θ i * oddInterFrame a r θ i * sin θ +
        σ ^ 2 * ((∑ i, oddInterFrame a r θ i ^ 2) * sin θ) := by
    intro θ
    rw [sum_mul, sum_mul, sum_mul, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [hsplit]
  have c1 : Continuous fun θ ↦ (∑ i, oddQRow a r θ i * oddQRow a r θ i) * sin θ :=
    (continuous_finsetSum _ fun i _ ↦ (hq i).mul (hq i)).mul continuous_sin
  have c2 : Continuous fun θ ↦
      2 * σ * ∑ i : Fin 3, oddQRow a r θ i * oddInterFrame a r θ i * sin θ :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ((hq i).mul (hg i)).mul continuous_sin)
  have c3 : Continuous fun θ ↦ σ ^ 2 * ((∑ i, oddInterFrame a r θ i ^ 2) * sin θ) :=
    continuous_const.mul ((continuous_finsetSum _ fun i _ ↦ (hg i).pow 2).mul continuous_sin)
  have c12 : Continuous fun θ ↦ (∑ i, oddQRow a r θ i * oddQRow a r θ i) * sin θ +
      2 * σ * ∑ i : Fin 3, oddQRow a r θ i * oddInterFrame a r θ i * sin θ := c1.add c2
  rw [intervalIntegral.integral_add (c12.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ ↦ (show Continuous fun θ ↦
      oddQRow a r θ i * oddInterFrame a r θ i * sin θ from
        ((hq i).mul (hg i)).mul continuous_sin).intervalIntegrable _ _]
  have hPP : r ^ 2 * ∫ θ in (0 : ℝ)..π, (∑ i, oddInterFrame a r θ i ^ 2) * sin θ =
      oddPPRadial a r := by
    rw [← sq_mul_integral_storedTable_sq_eq a hr.1]
    congr 1
    refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
    simp only [inner_frame_storedTable_eq a _ hr.1 hθ, oddInterFrame]
  have hqP (i : Fin 3) : r ^ 2 * ∫ θ in (0 : ℝ)..π,
      oddQRow a r θ i * oddInterFrame a r θ i * sin θ =
      ∑ l ∈ range 150, oddRadialFactor a i l r *
        ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * oddThetaMode i l θ * sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    have e : ∀ θ, r ^ 2 * (oddQRow a r θ i * oddInterFrame a r θ i * sin θ) =
        ∑ l ∈ range 150, oddRadialFactor a i l r *
          (oddQRow a r θ i * oddThetaMode i l θ * sin θ) := by
      intro θ
      rw [show r ^ 2 * (oddQRow a r θ i * oddInterFrame a r θ i * sin θ) =
        oddQRow a r θ i * (r ^ 2 * oddInterFrame a r θ i) * sin θ by ring,
        sq_mul_oddInterFrame a hr.1, mul_sum, sum_mul]
      exact sum_congr rfl fun l _ ↦ by ring
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun l _ ↦ (show Continuous fun θ ↦
      oddRadialFactor a i l r * (oddQRow a r θ i * oddThetaMode i l θ * sin θ) from
        continuous_const.mul (((hq i).mul (continuous_oddThetaMode i l)).mul
          continuous_sin)).intervalIntegrable _ _]
    exact sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _
  unfold oddTableRadial
  rw [← hPP, show gramRadialFunction publishedCompensation (oddCombinationFrame (oddW a) oddRoot)
      (oddCombinationFrame (oddW a) oddRoot) r = r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, oddQRow a r θ i * oddQRow a r θ i) * sin θ from rfl]
  simp only [← hqP]
  rw [← Finset.mul_sum, ← hσ]
  ring

/-- The sine-weighted angular pairing of a compensated odd frame row with an odd table mode is
smooth as a function of radius. -/
theorem contDiff_oddQPairing (a : Fin 25) (i : Fin 3) (l : ℕ) :
    ContDiff ℝ ∞ fun r ↦ ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * oddThetaMode i l θ * sin θ :=
  contDiff_frameAngularPairing publishedCompensation (fun m ↦ (oddMode m).kind)
    (fun m ↦ (oddMode m).degree) oddRoot (oddW a) i (continuous_oddThetaMode i l)

/-- **The radial function is smooth.** -/
theorem contDiff_oddTableRadial (a : Fin 25) : ContDiff ℝ ∞ (oddTableRadial a) :=
  ((contDiff_gramRadialFunction_oddCombination _ _ _ _).add (contDiff_const.mul
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun l _ ↦
      (contDiff_oddRadialFactor a i l).mul (contDiff_oddQPairing a i l)))).add
    (contDiff_const.mul (contDiff_oddPPRadial a))

end NavierStokes.Nonuniqueness.Determinant
