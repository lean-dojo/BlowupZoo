/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTablesSpec
public import NavierStokes.Nonuniqueness.Determinant.OddBallRemainder

/-!
# The frozen odd velocities along the radius

On the meridian at radius `r > 0`, `β = arctan (r / 22)`, the frame component `i` of the
velocity of the frozen field `F_b = -σ B b` of a stored field `B b` of scale `22` is
`-σ cos β ∑_l X_{bil}(β) Θ_{il}(θ)` (`inner_frame_frozenVelocity_eq_sum`) with the real first
stages `X_{bil}(β) = energyStageOne (B b) (velVec i) l β = ∑_m d_{bilm} cos ((2m+1)β)` and the
angular rows `Θ_{il} = velTheta i l` of the families `S_l`, `P̂_l` and `sin ((2l+2)θ)`,
`|Θ_{il}| ≤ famL1 (velFam i) l` (`abs_velTheta_le`). When the kernel `K` holds the data of the
fields (`IsVelData K B`), the radial factors `r² cos β X_{bil}(β)` (`velRadialFactor K`) are
trigonometric sums in `arctan (r / 22)` times `r²` of the data slots, with
`|⁽ⁿ⁾| ≤ ∑_s C(n,s) 32² (1/16)^s ‖d_{bil}‖₁ ∏_{t<n-s} (604 + 2t)/22` on `[0, 32]`
(`iteratedDerivBoundOn_velRadialFactor`).
-/
@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory Set Real Finset PDE.Analysis CAS.Numerics
open PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (trigFun trigArg)
open NavierStokes.Nonuniqueness.FiniteRank (cosOneTerms trigTermsEval_cosOneTerms
  trigTermsNorm_cosOneTerms trigTermsDegree_cosOneTerms trigTermsDegree_trigTermsMul_le
  contDiff_trigTermsEval_arctan iteratedDerivBoundOn_trigTerms_arctan arctan_div_mem cosTerms
  trigTermsEval_cosTerms trigTermsNorm_cosTerms trigTermsDegree_cosTerms_le)
open ResidualKernel (vSrc vTr)
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients)
open scoped RealInnerProductSpace ContDiff

/-! ### The frame components of the frozen velocities -/

/-- The frame components of the frozen velocities at every positive radius. -/
theorem inner_frame_frozenVelocity_eq {B : OddCoefficients 300 150} (hscale : B.scale = 22)
    (i : Fin 3) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ⟪frame θ 0 i, ((-Ball.eigenvectorNormalization) • B).cartesianVelocity (point r θ 0)⟫ =
      -Ball.eigenvectorNormalization * (Real.cos (arctan (r / 22)) *
        (B.velocityTrig i).eval (arctan (r / 22)) θ) := by
  have hβ := arctan_div_mem hr
  have htan : B.scale * Real.tan (arctan (r / 22)) = r := by
    rw [hscale, tan_arctan]; ring
  have hr' : 0 < B.scale * Real.tan (arctan (r / 22)) := by
    rw [htan]; exact hr
  rw [OddCoefficients.cartesianVelocity_smul, Pi.smul_apply, inner_smul_right,
    show point r θ 0 = point (B.scale * Real.tan (arctan (r / 22))) θ 0 by rw [htan],
    B.cartesianVelocity_point_eq_frameVector hr' θ 0, inner_frame_frameVector,
    compactifiedProfile_mul_tan _ (by rw [hscale]; norm_num)
      ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩]
  simp only [NavierStokes.SpectralProfile.CompactifiedTrig.profile]

/-- The angular row of the component `i` and the column `l`. -/
def velTheta (i : Fin 3) (l : ℕ) (θ : ℝ) : ℝ :=
  ∑ q ∈ range (velLen i), resFamExact (velFam i) l (2 * q + velPar i) *
    trigFun (decide (i ≠ 0)) (trigArg 300 (2 * q + velPar i) θ)

/-- The component angular family function is continuous, being the finite compact synthesis of its
exact Laurent coefficients. -/
theorem continuous_velTheta (i : Fin 3) (l : ℕ) : Continuous (velTheta i l) := by
  unfold velTheta trigArg
  exact continuous_finsetSum _ fun q _ ↦ continuous_const.mul
    ((Ball.continuous_trigFun _).comp (continuous_const.mul continuous_id))

/-- The angular family function is bounded uniformly by the ℓ¹ norm of its exact family row, using
unit sine/cosine bounds. -/
theorem abs_velTheta_le (i : Fin 3) (l : ℕ) (θ : ℝ) :
    |velTheta i l θ| ≤ famL1 (velFam i) l := by
  unfold velTheta famL1
  rw [resPar_velFam, show resFamLen (velFam i) = velLen i by fin_cases i <;> rfl]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_trigFun_le _ _)

/-- **The velocity tables as rows of the real first stages.** -/
theorem eval_velocityTrig_eq_sum (B : OddCoefficients 300 150) (i : Fin 3) (β θ : ℝ) :
    (B.velocityTrig i).eval β θ =
      ∑ l : Fin 150, energyStageOne B (velVec i) l β * velTheta i l θ := by
  rw [eval_velocityTrig_eq_trig]
  have hc : ∀ t ∈ range 601, fieldU B i β t * trigFun (decide (i ≠ 0)) (trigArg 300 t θ) =
      if t % 2 = velPar i ∧ t / 2 < velLen i then fieldU B i β t *
        trigFun (decide (i ≠ 0)) (trigArg 300 t θ) else 0 := fun t ht ↦ by
    by_cases h : t % 2 = velPar i
    · have hl := velLen_par_ge i
      have ht' := mem_range.mp ht
      rw [ite_eq_left ⟨h, by omega⟩]
    · rw [ite_eq_right (fun h' ↦ h h'.1)]
      have h0 : fieldU B i β t = 0 := by
        by_contra hne
        exact h (fieldU_par B i β t hne)
      rw [h0, zero_mul]
  rw [sum_congr rfl hc, sum_range_601_parity (velPar_lt i) (velLen_par i)]
  simp only [fieldU_eq_sum_energyStageOne, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  unfold velTheta
  rw [mul_sum]
  exact sum_congr rfl fun q _ ↦ by ring

/-- **The frame components of the frozen velocities along the radius.** -/
theorem inner_frame_frozenVelocity_eq_sum {B : OddCoefficients 300 150} (hscale : B.scale = 22)
    (i : Fin 3) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ⟪frame θ 0 i, ((-Ball.eigenvectorNormalization) • B).cartesianVelocity (point r θ 0)⟫ =
      -Ball.eigenvectorNormalization * ∑ l : Fin 150, Real.cos (arctan (r / 22)) *
        energyStageOne B (velVec i) l (arctan (r / 22)) * velTheta i l θ := by
  rw [inner_frame_frozenVelocity_eq hscale i hr, eval_velocityTrig_eq_sum, mul_sum]
  simp only [mul_assoc]

/-! ### The first-stage values as trigonometric sums -/

/-- The terms of `X_{bil}(β) = ∑_m d_{bilm} cos ((2m+1)β)` from the data slots of the kernel `K`. -/
def velInterTerms (K : ResidualKernel) (b : ℕ) (i : Fin 3) (l : ℕ) : List TrigTerm :=
  cosTerms (K.nrows (vSrc (velVec i)))
    (fun m ↦ (signedSlot 128 (150 * b + l) (K.dataRow (vSrc (velVec i)) m) : ℚ) / 2 ^ 37)
    fun m ↦ 2 * m + 1

variable {K : ResidualKernel} {B : ℕ → OddCoefficients 300 150}

/-- For a stored field and valid velocity data, the rational cosine-term list evaluates to the exact
component first-stage velocity row. -/
theorem trigTermsEval_velInterTerms (hK : IsVelData K B) {b : ℕ} (hb : b < 25) (i : Fin 3)
    (l : Fin 150) (β : ℝ) :
    trigTermsEval (velInterTerms K b i l) β = energyStageOne (B b) (velVec i) l β := by
  have hs : vSrc (velVec i) < 3 := vSrc_lt_of_isVelVec (isVelVec_velVec i)
  rw [velInterTerms, trigTermsEval_cosTerms, energyStageOne_of_isVelVec (B b) (isVelVec_velVec i),
    ← hK.nrows_eq hs]
  refine sum_congr rfl fun m hm ↦ ?_
  have h := hK.slot_eq hb hs l (mem_range.mp hm)
  push_cast
  rw [h, FiniteRank.cosMode]
  field_simp

/-- Valid velocity data give radial cosine degree at most 603, covering the longest overwritten
polar source. -/
theorem trigTermsDegree_velInterTerms_le (hK : IsVelData K B) (b : ℕ) (i : Fin 3) (l : ℕ) :
    trigTermsDegree (velInterTerms K b i l) ≤ 603 :=
  trigTermsDegree_cosTerms_le _ fun m hm ↦ by have := hK.nrows_le (vSrc (velVec i)); omega

/-- The norm of the terms of `X_{bil}`. -/
def velInterNorm (K : ResidualKernel) (b : ℕ) (i : Fin 3) (l : ℕ) : ℚ :=
  ∑ m ∈ range (K.nrows (vSrc (velVec i))),
    |(signedSlot 128 (150 * b + l) (K.dataRow (vSrc (velVec i)) m) : ℚ)| / 2 ^ 37

/-- The velocity-column trigonometric-term norm is exactly the absolute sum of its signed data slots
divided by `2^37`. -/
theorem trigTermsNorm_velInterTerms (K : ResidualKernel) (b : ℕ) (i : Fin 3) (l : ℕ) :
    trigTermsNorm (velInterTerms K b i l) = velInterNorm K b i l := by
  rw [velInterTerms, trigTermsNorm_cosTerms, velInterNorm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 37)]

/-- The rational absolute-amplitude sum of a velocity column is nonnegative for every kernel and
index. -/
theorem velInterNorm_nonneg (K : ResidualKernel) (b : ℕ) (i : Fin 3) (l : ℕ) :
    0 ≤ velInterNorm K b i l :=
  sum_nonneg fun _ _ ↦ by positivity

/-- For valid stored velocity data, the real amplitude norm is the checked absolute data-column
numerator divided by `2^37`. -/
theorem cast_velInterNorm (hK : IsVelData K B) {b : ℕ} (hb : b < 25) (i : Fin 3) (l : Fin 150) :
    (velInterNorm K b i l : ℝ) = (velColSum K i b l : ℝ) / 2 ^ 37 := by
  have hs : vSrc (velVec i) < 3 := vSrc_lt_of_isVelVec (isVelVec_velVec i)
  have e := hK.sum_abs_srcCoeff hb hs l
  rw [vSrc_velVec] at e
  rw [← e, velInterNorm, vSrc_velVec, hK.nrows_eq (by omega)]
  push_cast
  refine sum_congr rfl fun m hm ↦ ?_
  have h := hK.slot_eq hb (by omega : (i : ℕ) < 3) l
    (by rw [hK.nrows_eq (by omega)]; exact mem_range.mp hm)
  rw [h, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 37)]
  field_simp

/-! ### The radial factors -/

/-- The terms of `cos β · X_{bil}(β)`. -/
def velRadialTerms (K : ResidualKernel) (b : ℕ) (i : Fin 3) (l : ℕ) : List TrigTerm :=
  trigTermsMul cosOneTerms (velInterTerms K b i l)

/-- The radial factor `r² cos β X_{bil}(β)`, `β = arctan (r / 22)`. -/
def velRadialFactor (K : ResidualKernel) (b : ℕ) (i : Fin 3) (l : ℕ) (r : ℝ) : ℝ :=
  r ^ 2 * trigTermsEval (velRadialTerms K b i l) (arctan (r / 22))

/-- The smooth radial factor is exactly `r²*cos β` times the analytic velocity-stage row at `β =
arctan (r/22)`, for stored fields with valid data. -/
theorem velRadialFactor_eq (hK : IsVelData K B) {b : ℕ} (hb : b < 25) (i : Fin 3) (l : Fin 150)
    (r : ℝ) :
    velRadialFactor K b i l r = r ^ 2 * (Real.cos (arctan (r / 22)) *
      energyStageOne (B b) (velVec i) l (arctan (r / 22))) := by
  rw [velRadialFactor, velRadialTerms, trigTermsEval_trigTermsMul, trigTermsEval_cosOneTerms,
    trigTermsEval_velInterTerms hK hb]

/-- The radius-squared velocity factor is smooth on the whole real line, including radius zero, from
its finite trigonometric representation through arctangent. -/
theorem contDiff_velRadialFactor (K : ResidualKernel) (b : ℕ) (i : Fin 3) (l : ℕ) :
    ContDiff ℝ ∞ (velRadialFactor K b i l) :=
  (contDiff_id.pow 2).mul (contDiff_trigTermsEval_arctan _ 22)

/-- **The derivative bounds of the radial factors of the velocities.** -/
theorem iteratedDerivBoundOn_velRadialFactor (hK : IsVelData K B) (b : ℕ) (i : Fin 3) (l : ℕ) :
    IteratedDerivBoundOn (velRadialFactor K b i l) (Icc 0 32) fun n ↦
      ∑ s ∈ range (n + 1), (n.choose s : ℝ) * (32 ^ 2 * (2 / 32) ^ s) *
        ((velInterNorm K b i l : ℝ) * ∏ t ∈ range (n - s), ((604 + 2 * t : ℕ) : ℝ) / 22) := by
  have hr : IteratedDerivBoundOn (fun r : ℝ ↦ r ^ 2) (Icc 0 32) fun s ↦ 32 ^ 2 * (2 / 32) ^ s := by
    have h := iteratedDerivBoundOn_pow (R := 32) (s := Icc 0 32) (by norm_num)
      (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 2
    refine h.mono fun s ↦ le_of_eq ?_
    norm_num
  have hdeg : trigTermsDegree (velRadialTerms K b i l) ≤ 604 :=
    (trigTermsDegree_trigTermsMul_le _ _).trans (by
      rw [trigTermsDegree_cosOneTerms]
      have := trigTermsDegree_velInterTerms_le hK b i l
      omega)
  have hg := iteratedDerivBoundOn_trigTerms_arctan (velRadialTerms K b i l) hdeg (Icc 0 32)
  rw [velRadialTerms, trigTermsNorm_trigTermsMul, trigTermsNorm_cosOneTerms, one_mul,
    trigTermsNorm_velInterTerms] at hg
  exact hr.mul (contDiff_id.pow 2) (contDiff_trigTermsEval_arctan _ 22) hg

end NavierStokes.Nonuniqueness.Determinant
