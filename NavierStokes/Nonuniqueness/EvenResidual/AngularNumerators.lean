/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.FieldRows
public import NavierStokes.Nonuniqueness.Profile.AngularEigenfunction

/-!
# The angular Laplacian of an even field at a fixed `β`

The quotients of the velocity tables of an even field by `sin β` are series in `θ` at every `β`
with the rows `fieldRow src evenModeQuot` (`eval_divSinβ_velocityTrig_zero` and its companions):
the two sides are continuous in `β` and agree where `sin β ≠ 0`. The angular functions of the
profile satisfy the spherical equation `(sin θ P_l)' = μ_l sin θ S_l` with `S_l' = -P_l` and
`μ_l = (2l+2)(2l+3)` (`even_polar_flux`, `even_polar_second`), so the angular Laplacian is
`cos β / s²` times a series whose radial and polar parts are diagonal in the angular index,
`N_0 = -∑_l ((μ_l + 2) R_l + 2 μ_l Π_l) S_l` and `N_1 = -∑_l (μ_l Π_l + 2 R_l) P_l` with the
quotient rows `R_l`, `Π_l` (`eval_angularLaplacian_zero_eq`, `eval_angularLaplacian_one_eq`),
and whose azimuthal part is `∑_l W_l η_l` with the sine series
`η_l = ∑_{i < l} -2(2i+1) sin ((2i+1)θ) - (2l+1)(2l+2) sin ((2l+1)θ)` (`evenSwirlLapLaurent`,
`eval_angularLaplacian_two_eq`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination
  laurentCos_rowCombination laurentSin_rowCombination)
open NavierStokes.Nonuniqueness.Determinant (profScalarLaurent profScalarDerivLaurent
  profPolarLaurent profPolarDerivLaurent profSwirlLaurent profSwirlQuotLaurent
  laurentCos_profScalarLaurent laurentSin_profPolarLaurent laurentSin_profScalarDerivLaurent
  laurentCos_profPolarDerivLaurent laurentSin_profSwirlLaurent laurentCos_profSwirlQuotLaurent
  sin_mul_profSwirlQuot)
open NavierStokes.SpectralProfile.CompactifiedTrig (Supported swirlDivSinθ radialDθDivSinβθ
  polarDivSinβθ swirlDivSinβθ angularLaplacian eval_angularLaplacian_zero
  eval_angularLaplacian_one eval_angularLaplacian_two)
open FiniteRank.OddCoefficients (continuous_laurentCos)

variable {M L : ℕ} (B : DecayingCoefficients M L)

private theorem continuous_laurentSin' (T : ℕ) (φ : ℕ → ℝ) : Continuous (laurentSin T φ) := by
  unfold laurentSin; fun_prop

/-! ### Angular rows and the spherical equation -/

/-- The even scalar Laurent row represents the normalized scalar Legendre basis, identifying
coefficient synthesis with the angular eigenfunction used in the differential equation. -/
theorem laurentCos_profScalarLaurent_eq (l : Fin L) :
    laurentCos (2 * L) (profScalarLaurent L l) = scalarAngularBasis L l := by
  funext θ
  rw [laurentCos_profScalarLaurent, scalarAngularBasis]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast; ring_nf

/-- The even polar Laurent row represents the corresponding polar angular basis, with the sine
convention inherited from the derivative of the scalar basis. -/
theorem laurentSin_profPolarLaurent_eq (l : Fin L) :
    laurentSin (2 * L) (profPolarLaurent L l) = polarAngularBasis L l := by
  funext θ
  rw [laurentSin_profPolarLaurent, polarAngularBasis]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast; ring_nf

/-- Differentiating the scalar cosine row gives its scalar-derivative sine row; this is the negative
polar angular basis. -/
theorem hasDerivAt_laurentCos_profScalarLaurent (l : Fin L) (θ : ℝ) :
    HasDerivAt (laurentCos (2 * L) (profScalarLaurent L l))
      (laurentSin (2 * L) (profScalarDerivLaurent L l) θ) θ := by
  rw [laurentCos_profScalarLaurent_eq]
  convert hasDerivAt_scalarAngularBasis L l θ using 1
  rw [laurentSin_profScalarDerivLaurent, polarAngularBasis, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast; ring_nf

/-- The second `θ` derivative `-∑_j (2j)³ conv_{l j} sin (2jθ)` of the polar rows. -/
def evenPolarDeriv2Laurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin (L + 1), sinLaurent (2 * L) (2 * j) (-(2 * (j : ℝ)) ^ 3 * evenAngularConversion L l j) i

/-- The second derivative of the polar sine row has coefficients weighted by the negative cube of
each even frequency, on the original center `2*L`. -/
theorem laurentSin_evenPolarDeriv2Laurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (evenPolarDeriv2Laurent L l) θ = ∑ j : Fin (L + 1),
      -(2 * (j : ℝ)) ^ 3 * (evenAngularConversion L l j : ℝ) * Real.sin ((2 * j : ℕ) * θ) := by
  rw [show evenPolarDeriv2Laurent L l = fun i ↦ ∑ j : Fin (L + 1), sinLaurent (2 * L) (2 * j)
    (-(2 * (j : ℝ)) ^ 3 * evenAngularConversion L l j) i from rfl, laurentSin_sum]
  exact sum_congr rfl fun j _ ↦ laurentSin_sinLaurent (by omega) _ θ

/-- The derivative of the polar sine synthesis is its polar-derivative cosine synthesis, including
at the angular poles. -/
theorem hasDerivAt_laurentSin_profPolarLaurent (l : Fin L) (θ : ℝ) :
    HasDerivAt (laurentSin (2 * L) (profPolarLaurent L l))
      (laurentCos (2 * L) (profPolarDerivLaurent L l) θ) θ := by
  have h := HasDerivAt.fun_sum (u := univ) fun (j : Fin (L + 1)) _ ↦
    (((hasDerivAt_id θ).const_mul ((2 * j : ℕ) : ℝ)).sin).const_mul
      (2 * (j : ℝ) * (evenAngularConversion L l j : ℝ))
  simp only [id_eq, mul_one] at h
  convert h using 1
  · funext t; rw [laurentSin_profPolarLaurent]
  · rw [laurentCos_profPolarDerivLaurent]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast; ring_nf

/-- Differentiating the polar-derivative cosine synthesis gives the second polar derivative
represented by `evenPolarDeriv2Laurent`. -/
theorem hasDerivAt_laurentCos_profPolarDerivLaurent (l : Fin L) (θ : ℝ) :
    HasDerivAt (laurentCos (2 * L) (profPolarDerivLaurent L l))
      (laurentSin (2 * L) (evenPolarDeriv2Laurent L l) θ) θ := by
  have h := HasDerivAt.fun_sum (u := univ) fun (j : Fin (L + 1)) _ ↦
    (((hasDerivAt_id θ).const_mul ((2 * j : ℕ) : ℝ)).cos).const_mul
      (2 * (j : ℝ) * (2 * (j : ℝ) * (evenAngularConversion L l j : ℝ)))
  simp only [id_eq, mul_one] at h
  convert h using 1
  · funext t; rw [laurentCos_profPolarDerivLaurent]
  · rw [laurentSin_evenPolarDeriv2Laurent]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast; ring_nf

/-- `cos θ P_l + sin θ P_l' = μ_l sin θ S_l`. -/
theorem even_polar_flux (l : Fin L) (θ : ℝ) :
    Real.cos θ * laurentSin (2 * L) (profPolarLaurent L l) θ +
        Real.sin θ * laurentCos (2 * L) (profPolarDerivLaurent L l) θ =
      evenAngularEigenvalue l * Real.sin θ * laurentCos (2 * L) (profScalarLaurent L l) θ := by
  have h := (Real.hasDerivAt_sin θ).fun_mul (hasDerivAt_laurentSin_profPolarLaurent l θ)
  rw [laurentSin_profPolarLaurent_eq] at h
  rw [laurentCos_profScalarLaurent_eq, laurentSin_profPolarLaurent_eq]
  exact h.unique (hasDerivAt_angularFlux L l θ)

/-- `sin² θ P_l'' + sin θ cos θ P_l' - P_l = -μ_l sin² θ P_l`. -/
theorem even_polar_second (l : Fin L) (θ : ℝ) :
    Real.sin θ ^ 2 * laurentSin (2 * L) (evenPolarDeriv2Laurent L l) θ +
        Real.sin θ * Real.cos θ * laurentCos (2 * L) (profPolarDerivLaurent L l) θ -
        laurentSin (2 * L) (profPolarLaurent L l) θ =
      -(evenAngularEigenvalue l * Real.sin θ ^ 2 *
        laurentSin (2 * L) (profPolarLaurent L l) θ) := by
  have hF : (fun t ↦ Real.cos t * laurentSin (2 * L) (profPolarLaurent L l) t +
      Real.sin t * laurentCos (2 * L) (profPolarDerivLaurent L l) t) =
      fun t ↦ evenAngularEigenvalue l * Real.sin t *
        laurentCos (2 * L) (profScalarLaurent L l) t :=
    funext fun t ↦ even_polar_flux l t
  have h1 := ((Real.hasDerivAt_cos θ).fun_mul (hasDerivAt_laurentSin_profPolarLaurent l θ)).fun_add
    ((Real.hasDerivAt_sin θ).fun_mul (hasDerivAt_laurentCos_profPolarDerivLaurent l θ))
  have h2 := ((Real.hasDerivAt_sin θ).const_mul (evenAngularEigenvalue l)).fun_mul
    (hasDerivAt_laurentCos_profScalarLaurent l θ)
  rw [hF] at h1
  have e := h1.unique h2
  have flux := even_polar_flux l θ
  have hs := Real.sin_sq_add_cos_sq θ
  have hd : laurentSin (2 * L) (profScalarDerivLaurent L l) θ =
      -laurentSin (2 * L) (profPolarLaurent L l) θ := by
    rw [laurentSin_profScalarDerivLaurent, laurentSin_profPolarLaurent, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hd] at e
  set P := laurentSin (2 * L) (profPolarLaurent L l) θ
  set P' := laurentCos (2 * L) (profPolarDerivLaurent L l) θ
  set P'' := laurentSin (2 * L) (evenPolarDeriv2Laurent L l) θ
  set S := laurentCos (2 * L) (profScalarLaurent L l) θ
  set μ := evenAngularEigenvalue l
  have e' : -Real.sin θ * P + Real.cos θ * P' + (Real.cos θ * P' + Real.sin θ * P'') =
      μ * Real.cos θ * S + μ * Real.sin θ * -P := by linarith
  linear_combination Real.sin θ * e' - Real.cos θ * flux + P * hs

/-! ### Quotients by `sin β` -/

private theorem continuous_rowComb_cos (src : ℕ) (K : Fin L → ℕ → ℝ) (θ : ℝ) :
    Continuous fun β ↦ laurentCos (2 * L) (rowCombination (fun l ↦
      fieldRow B src evenModeQuot l β) K) θ := by
  simp only [laurentCos_rowCombination]
  exact continuous_finsetSum _ fun l _ ↦
    (continuous_fieldRow B src continuous_evenModeQuot l).mul continuous_const

private theorem continuous_rowComb_sin (src : ℕ) (K : Fin L → ℕ → ℝ) (θ : ℝ) :
    Continuous fun β ↦ laurentSin (2 * L) (rowCombination (fun l ↦
      fieldRow B src evenModeQuot l β) K) θ := by
  simp only [laurentSin_rowCombination]
  exact continuous_finsetSum _ fun l _ ↦
    (continuous_fieldRow B src continuous_evenModeQuot l).mul continuous_const

/-- The regularized radial velocity quotient by `sin β` is synthesized from the even-mode quotient
rows and scalar angular rows. Continuity extends the identity to `sin β = 0`. -/
theorem eval_divSinβ_velocityTrig_zero (β θ : ℝ) :
    (divSinβ (B.velocityTrig 0)).eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ fieldRow B 0 evenModeQuot l β)
        (profScalarLaurent L)) θ := by
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    ((divSinβ (B.velocityTrig 0)).continuous_eval_β θ) (continuous_rowComb_cos B 0 _ θ)
    fun β (hβ : Real.sin β ≠ 0) ↦ ?_) β
  rw [eval_divSinβ_eq_div _ (B.velocityTrig_supported.coeff_cos_β 0) hβ, eval_velocityTrig_zero,
    div_eq_iff hβ, laurentCos_rowCombination, laurentCos_rowCombination, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sin_mul_fieldRow_evenModeQuot]; ring

/-- The regularized polar velocity quotient by `sin β` uses the overwritten polar coefficient array
and polar sine rows; the identity also holds at radial poles. -/
theorem eval_divSinβ_velocityTrig_one (β θ : ℝ) :
    (divSinβ (B.velocityTrig 1)).eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ fieldRow B 1 evenModeQuot l β)
        (profPolarLaurent L)) θ := by
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    ((divSinβ (B.velocityTrig 1)).continuous_eval_β θ) (continuous_rowComb_sin B 1 _ θ)
    fun β (hβ : Real.sin β ≠ 0) ↦ ?_) β
  rw [eval_divSinβ_eq_div _ (B.velocityTrig_supported.coeff_cos_β 1) hβ, eval_velocityTrig_one,
    div_eq_iff hβ, laurentSin_rowCombination, laurentSin_rowCombination, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sin_mul_fieldRow_evenModeQuot]; ring

/-- The regularized swirl velocity quotient by `sin β` uses the swirl coefficient array and its
odd-frequency angular sine rows, including radial poles. -/
theorem eval_divSinβ_velocityTrig_two (β θ : ℝ) :
    (divSinβ (B.velocityTrig 2)).eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ fieldRow B 2 evenModeQuot l β)
        (profSwirlLaurent L)) θ := by
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    ((divSinβ (B.velocityTrig 2)).continuous_eval_β θ) (continuous_rowComb_sin B 2 _ θ)
    fun β (hβ : Real.sin β ≠ 0) ↦ ?_) β
  rw [eval_divSinβ_eq_div _ (B.velocityTrig_supported.coeff_cos_β 2) hβ, eval_velocityTrig_two,
    div_eq_iff hβ, laurentSin_rowCombination, laurentSin_rowCombination, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sin_mul_fieldRow_evenModeQuot]; ring

/-! ### `θ` derivatives of the quotients -/

/-- The angular derivative of the regularized radial quotient is obtained by replacing each scalar
angular row by its first derivative, leaving the radial quotient coefficients fixed. -/
theorem eval_dθ_divSinβ_velocityTrig_zero (β θ : ℝ) :
    (divSinβ (B.velocityTrig 0)).dθ.eval β θ =
      ∑ l : Fin L, fieldRow B 0 evenModeQuot l β *
        laurentSin (2 * L) (profScalarDerivLaurent L l) θ :=
  FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ (fun l θ ↦
    laurentCos (2 * L) (profScalarLaurent L l) θ) _
    (fun β θ ↦ by rw [eval_divSinβ_velocityTrig_zero, laurentCos_rowCombination])
    (fun l θ ↦ hasDerivAt_laurentCos_profScalarLaurent l θ) β θ

private theorem laurentSin_profScalarDerivLaurent_eq (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (profScalarDerivLaurent L l) θ =
      -laurentSin (2 * L) (profPolarLaurent L l) θ := by
  rw [laurentSin_profScalarDerivLaurent, laurentSin_profPolarLaurent, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The second angular derivative of the radial quotient uses the negative polar-derivative cosine
row; no division by `sin β` remains in this representation. -/
theorem eval_dθ_dθ_divSinβ_velocityTrig_zero (β θ : ℝ) :
    (divSinβ (B.velocityTrig 0)).dθ.dθ.eval β θ =
      ∑ l : Fin L, fieldRow B 0 evenModeQuot l β *
        -laurentCos (2 * L) (profPolarDerivLaurent L l) θ :=
  FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ (fun l θ ↦
    -laurentSin (2 * L) (profPolarLaurent L l) θ) _
    (fun β θ ↦ by
      rw [eval_dθ_divSinβ_velocityTrig_zero]
      exact sum_congr rfl fun l _ ↦ by rw [laurentSin_profScalarDerivLaurent_eq])
    (fun l θ ↦ (hasDerivAt_laurentSin_profPolarLaurent l θ).neg) β θ

/-- The angular derivative of the polar quotient uses the polar-derivative cosine rows with the same
overwritten polar quotient coefficients. -/
theorem eval_dθ_divSinβ_velocityTrig_one (β θ : ℝ) :
    (divSinβ (B.velocityTrig 1)).dθ.eval β θ =
      ∑ l : Fin L, fieldRow B 1 evenModeQuot l β *
        laurentCos (2 * L) (profPolarDerivLaurent L l) θ :=
  FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ (fun l θ ↦
    laurentSin (2 * L) (profPolarLaurent L l) θ) _
    (fun β θ ↦ by rw [eval_divSinβ_velocityTrig_one, laurentSin_rowCombination])
    (fun l θ ↦ hasDerivAt_laurentSin_profPolarLaurent l θ) β θ

/-- The second angular derivative of the polar quotient uses the cubically frequency-weighted sine
row, valid also where `sin β` vanishes. -/
theorem eval_dθ_dθ_divSinβ_velocityTrig_one (β θ : ℝ) :
    (divSinβ (B.velocityTrig 1)).dθ.dθ.eval β θ =
      ∑ l : Fin L, fieldRow B 1 evenModeQuot l β *
        laurentSin (2 * L) (evenPolarDeriv2Laurent L l) θ :=
  FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ (fun l θ ↦
    laurentCos (2 * L) (profPolarDerivLaurent L l) θ) _
    (eval_dθ_divSinβ_velocityTrig_one B)
    (fun l θ ↦ hasDerivAt_laurentCos_profPolarDerivLaurent l θ) β θ

/-! ### The radial and polar numerators -/

private theorem continuous_mu_sub (src : ℕ) (β : ℝ) (c : ℝ) :
    Continuous fun θ ↦ c * ∑ l : Fin L, fieldRow B src evenModeQuot l β *
      (evenAngularEigenvalue l * laurentCos (2 * L) (profScalarLaurent L l) θ -
        laurentCos (2 * L) (profPolarDerivLaurent L l) θ) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    ((continuous_const.mul (continuous_laurentCos _ _)).sub (continuous_laurentCos _ _)))

/-- `cos θ · ∂_θ U_0 / (sin β sin θ) = -∑_l R_l (μ_l S_l - P_l')`. -/
theorem cos_mul_radialDθDivSinβθ (β θ : ℝ) :
    Real.cos θ * (radialDθDivSinβθ B.velocityTrig).eval β θ =
      -1 * ∑ l : Fin L, fieldRow B 0 evenModeQuot l β *
        (evenAngularEigenvalue l * laurentCos (2 * L) (profScalarLaurent L l) θ -
          laurentCos (2 * L) (profPolarDerivLaurent L l) θ) := by
  have hU := B.velocityTrig_supported
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    (Real.continuous_cos.mul ((radialDθDivSinβθ B.velocityTrig).continuous_eval_θ β))
    (continuous_mu_sub B 0 β (-1)) fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  refine mul_right_cancel₀ hθ ?_
  rw [Pi.mul_apply, mul_assoc, hU.eval_radialDθDivSinβθ_mul_sin,
    eval_dθ_divSinβ_velocityTrig_zero]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  have := even_polar_flux l θ
  rw [laurentSin_profScalarDerivLaurent_eq]
  linear_combination (-(fieldRow B 0 evenModeQuot l β)) * this

/-- `cos θ · U_1 / (sin β sin θ) = ∑_l Π_l (μ_l S_l - P_l')`. -/
theorem cos_mul_polarDivSinβθ (β θ : ℝ) :
    Real.cos θ * (polarDivSinβθ B.velocityTrig).eval β θ =
      1 * ∑ l : Fin L, fieldRow B 1 evenModeQuot l β *
        (evenAngularEigenvalue l * laurentCos (2 * L) (profScalarLaurent L l) θ -
          laurentCos (2 * L) (profPolarDerivLaurent L l) θ) := by
  have hU := B.velocityTrig_supported
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    (Real.continuous_cos.mul ((polarDivSinβθ B.velocityTrig).continuous_eval_θ β))
    (continuous_mu_sub B 1 β 1) fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  refine mul_right_cancel₀ hθ ?_
  rw [Pi.mul_apply, mul_assoc, hU.eval_polarDivSinβθ_mul_sin, eval_divSinβ_velocityTrig_one,
    laurentSin_rowCombination]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  have := even_polar_flux l θ
  linear_combination (fieldRow B 1 evenModeQuot l β) * this

/-- **The radial angular Laplacian** `(cos β / s²) N_0`,
`N_0 = -∑_l ((μ_l + 2) R_l + 2 μ_l Π_l) S_l`. -/
theorem eval_angularLaplacian_zero_eq {Nβ Nθ : ℕ} (h₁ : 2 * M + 2 + 1 ≤ Nβ)
    (h₂ : 2 * L + 1 ≤ Nθ) (s β θ : ℝ) :
    (angularLaplacian s B.velocityTrig 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / s ^ 2 * Real.cos β * ∑ l : Fin L,
        -((evenAngularEigenvalue l + 2) * fieldRow B 0 evenModeQuot l β +
          2 * evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β) *
        laurentCos (2 * L) (profScalarLaurent L l) θ := by
  have hU := B.velocityTrig_supported
  have h1 := eval_dθ_mul_sin_θ hU.eval_radialDθDivSinβθ_mul_sin β θ
  have h2 := eval_dθ_mul_sin_θ hU.eval_polarDivSinβθ_mul_sin β θ
  have c1 := cos_mul_radialDθDivSinβθ B β θ
  have c2 := cos_mul_polarDivSinβθ B β θ
  rw [eval_angularLaplacian_zero s B.velocityTrig β θ h₁ h₂]
  congr 1
  have e : 2 * Real.cos θ * (radialDθDivSinβθ B.velocityTrig).eval β θ +
        Real.sin θ * (radialDθDivSinβθ B.velocityTrig).dθ.eval β θ -
        2 * (divSinβ (B.velocityTrig 0)).eval β θ -
        4 * Real.cos θ * (polarDivSinβθ B.velocityTrig).eval β θ -
        2 * Real.sin θ * (polarDivSinβθ B.velocityTrig).dθ.eval β θ =
      Real.cos θ * (radialDθDivSinβθ B.velocityTrig).eval β θ +
        (divSinβ (B.velocityTrig 0)).dθ.dθ.eval β θ -
        2 * (divSinβ (B.velocityTrig 0)).eval β θ -
        2 * (Real.cos θ * (polarDivSinβθ B.velocityTrig).eval β θ) -
        2 * (divSinβ (B.velocityTrig 1)).dθ.eval β θ := by
    linear_combination h1 - 2 * h2
  rw [e, c1, c2, eval_dθ_dθ_divSinβ_velocityTrig_zero, eval_dθ_divSinβ_velocityTrig_one,
    eval_divSinβ_velocityTrig_zero, laurentCos_rowCombination]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **The polar angular Laplacian** `(cos β / s²) N_1`, `N_1 = -∑_l (μ_l Π_l + 2 R_l) P_l`. -/
theorem eval_angularLaplacian_one_eq {Nβ Nθ : ℕ} (h₁ : 2 * M + 2 + 1 ≤ Nβ)
    (h₂ : 2 * L + 1 ≤ Nθ) (s β θ : ℝ) :
    (angularLaplacian s B.velocityTrig 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / s ^ 2 * Real.cos β * ∑ l : Fin L,
        -(evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β +
          2 * fieldRow B 0 evenModeQuot l β) * laurentSin (2 * L) (profPolarLaurent L l) θ := by
  have hU := B.velocityTrig_supported
  rw [eval_angularLaplacian_one s B.velocityTrig β θ h₁ h₂]
  congr 1
  have hcont : Continuous fun θ ↦ ∑ l : Fin L,
      -(evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β +
        2 * fieldRow B 0 evenModeQuot l β) * laurentSin (2 * L) (profPolarLaurent L l) θ :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_laurentSin' _ _)
  have hlhs : Continuous fun θ ↦ -2 * Real.sin θ * (polarDivSinβθ B.velocityTrig).eval β θ +
      3 * Real.cos θ * (polarDivSinβθ B.velocityTrig).dθ.eval β θ +
      Real.sin θ * (polarDivSinβθ B.velocityTrig).dθ.dθ.eval β θ +
      2 * (divSinβ (B.velocityTrig 0)).dθ.eval β θ := by
    have := (polarDivSinβθ B.velocityTrig).continuous_eval_θ β
    have := (polarDivSinβθ B.velocityTrig).dθ.continuous_eval_θ β
    have := (polarDivSinβθ B.velocityTrig).dθ.dθ.continuous_eval_θ β
    have := (divSinβ (B.velocityTrig 0)).dθ.continuous_eval_θ β
    fun_prop
  refine congrFun (Continuous.ext_on dense_sin_ne_zero hlhs hcont
    fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  have hs2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ
  refine mul_left_cancel₀ hs2 ?_
  have hX := hU.eval_polarDivSinβθ_mul_sin β θ
  have h2 := eval_dθ_mul_sin_θ hU.eval_polarDivSinβθ_mul_sin β θ
  have h2' := eval_dθ_dθ_mul_sin_θ hU.eval_polarDivSinβθ_mul_sin β θ
  have hsec : ∑ l : Fin L, fieldRow B 1 evenModeQuot l β *
      (Real.sin θ ^ 2 * laurentSin (2 * L) (evenPolarDeriv2Laurent L l) θ +
        Real.sin θ * Real.cos θ * laurentCos (2 * L) (profPolarDerivLaurent L l) θ -
        laurentSin (2 * L) (profPolarLaurent L l) θ) = ∑ l : Fin L, fieldRow B 1 evenModeQuot l β *
      -(evenAngularEigenvalue l * Real.sin θ ^ 2 * laurentSin (2 * L) (profPolarLaurent L l) θ) :=
    sum_congr rfl fun l _ ↦ by rw [even_polar_second l θ]
  have hU1 := eval_divSinβ_velocityTrig_one B β θ
  have hdU1 := eval_dθ_divSinβ_velocityTrig_one B β θ
  have hddU1 := eval_dθ_dθ_divSinβ_velocityTrig_one B β θ
  have hdU0 := eval_dθ_divSinβ_velocityTrig_zero B β θ
  rw [laurentSin_rowCombination] at hU1
  have hsum1 : ∑ l : Fin L, fieldRow B 1 evenModeQuot l β *
      (Real.sin θ ^ 2 * laurentSin (2 * L) (evenPolarDeriv2Laurent L l) θ +
        Real.sin θ * Real.cos θ * laurentCos (2 * L) (profPolarDerivLaurent L l) θ -
        laurentSin (2 * L) (profPolarLaurent L l) θ) =
      Real.sin θ ^ 2 * (divSinβ (B.velocityTrig 1)).dθ.dθ.eval β θ +
      Real.sin θ * Real.cos θ * (divSinβ (B.velocityTrig 1)).dθ.eval β θ -
      (divSinβ (B.velocityTrig 1)).eval β θ := by
    rw [hU1, hdU1, hddU1, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have hsum2 : Real.sin θ ^ 2 * ∑ l : Fin L,
      -(evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β +
        2 * fieldRow B 0 evenModeQuot l β) * laurentSin (2 * L) (profPolarLaurent L l) θ =
      ∑ l : Fin L, fieldRow B 1 evenModeQuot l β *
        -(evenAngularEigenvalue l * Real.sin θ ^ 2 * laurentSin (2 * L) (profPolarLaurent L l) θ) +
      2 * Real.sin θ ^ 2 * (divSinβ (B.velocityTrig 0)).dθ.eval β θ := by
    rw [hdU0, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [laurentSin_profScalarDerivLaurent_eq]
    ring
  rw [hsum2, ← hsec, hsum1]
  linear_combination Real.sin θ ^ 2 * h2' + Real.sin θ * Real.cos θ * h2 - hX -
    Real.sin θ * (polarDivSinβθ B.velocityTrig).eval β θ * Real.sin_sq_add_cos_sq θ

/-! ### The swirl numerator -/

/-- The swirl quotient `sin ((2n+1)θ) / sin θ = ∑_{k ≤ n} c_k cos (2kθ)`, `c_0 = 1`, `c_k = 2`. -/
def swirlQuotFun (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (if k = 0 then 1 else 2) * Real.cos ((2 * k : ℕ) * θ)

/-- Its `θ` derivative. -/
def swirlQuotFunD (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (if k = 0 then 1 else 2) * (-((2 * k : ℕ) : ℝ) *
    Real.sin ((2 * k : ℕ) * θ))

/-- Its second `θ` derivative. -/
def swirlQuotFunDD (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (if k = 0 then 1 else 2) * (-((2 * k : ℕ) : ℝ) ^ 2 *
    Real.cos ((2 * k : ℕ) * θ))

/-- The angular Laplacian numerator of `sin ((2n+1)θ)`:
`∑_{i < n} -2(2i+1) sin ((2i+1)θ) - (2n+1)(2n+2) sin ((2n+1)θ)`. -/
def swirlLapFun (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ i ∈ range n, -(2 * (2 * (i : ℝ) + 1)) * Real.sin ((2 * i + 1 : ℕ) * θ) -
    (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * Real.sin ((2 * n + 1 : ℕ) * θ)

/-- The regularized quotient of the odd swirl mode by `sin θ` differentiates termwise as the finite
even-frequency cosine sum defining `swirlQuotFunD`. -/
theorem hasDerivAt_swirlQuotFun (n : ℕ) (θ : ℝ) :
    HasDerivAt (swirlQuotFun n) (swirlQuotFunD n θ) θ := by
  have h : HasDerivAt (fun t ↦ ∑ k ∈ range (n + 1), (if k = 0 then (1 : ℝ) else 2) *
      Real.cos (((2 * k : ℕ) : ℝ) * t)) (∑ k ∈ range (n + 1), (if k = 0 then (1 : ℝ) else 2) *
      (-Real.sin (((2 * k : ℕ) : ℝ) * θ) * (((2 * k : ℕ) : ℝ) * 1))) θ :=
    HasDerivAt.fun_sum fun k _ ↦ (((hasDerivAt_id θ).const_mul _).cos).const_mul _
  refine h.congr_deriv ?_
  unfold swirlQuotFunD
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- The second derivative of the swirl quotient is the finite cosine sum with each nonconstant
coefficient multiplied by the negative square of its frequency. -/
theorem hasDerivAt_swirlQuotFunD (n : ℕ) (θ : ℝ) :
    HasDerivAt (swirlQuotFunD n) (swirlQuotFunDD n θ) θ := by
  have h : HasDerivAt (fun t ↦ ∑ k ∈ range (n + 1), (if k = 0 then (1 : ℝ) else 2) *
      (-((2 * k : ℕ) : ℝ) * Real.sin (((2 * k : ℕ) : ℝ) * t)))
      (∑ k ∈ range (n + 1), (if k = 0 then (1 : ℝ) else 2) *
      (-((2 * k : ℕ) : ℝ) * (Real.cos (((2 * k : ℕ) : ℝ) * θ) * (((2 * k : ℕ) : ℝ) * 1)))) θ :=
    HasDerivAt.fun_sum fun k _ ↦ ((((hasDerivAt_id θ).const_mul _).sin).const_mul _).const_mul _
  refine h.congr_deriv ?_
  unfold swirlQuotFunDD
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- `-2 sin θ D + 3 cos θ D' + sin θ D'' = η` for the swirl quotient `D = sin ((2n+1)θ) / sin θ`. -/
theorem swirlLap_identity (n : ℕ) (θ : ℝ) :
    -2 * Real.sin θ * swirlQuotFun n θ + 3 * Real.cos θ * swirlQuotFunD n θ +
      Real.sin θ * swirlQuotFunDD n θ = swirlLapFun n θ := by
  induction n with
  | zero => simp [swirlQuotFun, swirlQuotFunD, swirlQuotFunDD, swirlLapFun]
  | succ n ih =>
    have eQ : swirlQuotFun (n + 1) θ = swirlQuotFun n θ + 2 * Real.cos ((2 * (n + 1) : ℕ) * θ) := by
      rw [swirlQuotFun, sum_range_succ, ← swirlQuotFun, ite_eq_right (by omega)]
    have eD : swirlQuotFunD (n + 1) θ = swirlQuotFunD n θ +
        2 * (-((2 * (n + 1) : ℕ) : ℝ) * Real.sin ((2 * (n + 1) : ℕ) * θ)) := by
      rw [swirlQuotFunD, sum_range_succ, ← swirlQuotFunD, ite_eq_right (by omega)]
    have eDD : swirlQuotFunDD (n + 1) θ = swirlQuotFunDD n θ +
        2 * (-((2 * (n + 1) : ℕ) : ℝ) ^ 2 * Real.cos ((2 * (n + 1) : ℕ) * θ)) := by
      rw [swirlQuotFunDD, sum_range_succ, ← swirlQuotFunDD, ite_eq_right (by omega)]
    have eL : swirlLapFun (n + 1) θ = swirlLapFun n θ +
        (2 * (n : ℝ) + 1) * (2 * (n : ℝ)) * Real.sin ((2 * n + 1 : ℕ) * θ) -
        (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 4) * Real.sin ((2 * (n + 1) + 1 : ℕ) * θ) := by
      simp only [swirlLapFun, sum_range_succ]
      push_cast
      ring
    rw [eQ, eD, eDD, eL, ← ih]
    set a := ((2 * (n + 1) : ℕ) : ℝ) * θ
    have e1 : ((2 * (n + 1) + 1 : ℕ) : ℝ) * θ = a + θ := by simp only [a]; push_cast; ring
    have e2 : ((2 * n + 1 : ℕ) : ℝ) * θ = a - θ := by simp only [a]; push_cast; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    push_cast
    ring

/-- The rows of the angular Laplacian numerators of the swirl rows on the window `2L`. -/
def evenSwirlLapLaurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ k ∈ range l, sinLaurent (2 * L) (2 * k + 1) (-(2 * (2 * (k : ℝ) + 1))) i +
    sinLaurent (2 * L) (2 * l + 1) (-((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2))) i

/-- The swirl angular-Laplacian row synthesizes the lower odd-frequency correction and the final
eigenvalue-weighted mode, keeping the pole cancellation in polynomial form. -/
theorem laurentSin_evenSwirlLapLaurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (evenSwirlLapLaurent L l) θ = swirlLapFun l θ := by
  have hsplit : evenSwirlLapLaurent L l = (fun i ↦ ∑ k ∈ range l, sinLaurent (2 * L) (2 * k + 1)
      (-(2 * (2 * (k : ℝ) + 1))) i) + sinLaurent (2 * L) (2 * l + 1)
      (-((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2))) := rfl
  rw [hsplit, laurentSin_add, laurentSin_sum, laurentSin_sinLaurent (by omega), swirlLapFun]
  rw [sum_congr rfl fun k hk ↦ laurentSin_sinLaurent (T := 2 * L) (f := 2 * k + 1)
    (by have := mem_range.mp hk; omega) _ θ]
  ring

/-- `U_2 / (sin β sin θ) = ∑_l W_l D_l` with the quotient rows `W_l`. -/
theorem eval_swirlDivSinβθ (β θ : ℝ) :
    (swirlDivSinβθ B.velocityTrig).eval β θ =
      ∑ l : Fin L, fieldRow B 2 evenModeQuot l β * swirlQuotFun l θ := by
  have hU := B.velocityTrig_supported
  have hcont : Continuous fun θ ↦ ∑ l : Fin L, fieldRow B 2 evenModeQuot l β * swirlQuotFun l θ :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (by unfold swirlQuotFun; fun_prop)
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    ((swirlDivSinβθ B.velocityTrig).continuous_eval_θ β) hcont
    fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  refine mul_right_cancel₀ hθ ?_
  rw [hU.eval_swirlDivSinβθ_mul_sin, eval_divSinβ_velocityTrig_two, laurentSin_rowCombination,
    sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [laurentSin_profSwirlLaurent, swirlQuotFun, mul_assoc, mul_comm _ (Real.sin θ),
    sin_mul_profSwirlQuot]
  push_cast
  ring_nf

/-- **The azimuthal angular Laplacian** `(cos β / s²) ∑_l W_l η_l`. -/
theorem eval_angularLaplacian_two_eq {Nβ Nθ : ℕ} (h₁ : 2 * M + 2 + 1 ≤ Nβ)
    (h₂ : 2 * L + 1 ≤ Nθ) (s β θ : ℝ) :
    (angularLaplacian s B.velocityTrig 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / s ^ 2 * Real.cos β * ∑ l : Fin L, fieldRow B 2 evenModeQuot l β *
        laurentSin (2 * L) (evenSwirlLapLaurent L l) θ := by
  rw [eval_angularLaplacian_two s B.velocityTrig β θ h₁ h₂]
  congr 1
  have hX := eval_swirlDivSinβθ B
  have hD : ∀ β θ, (swirlDivSinβθ B.velocityTrig).dθ.eval β θ =
      ∑ l : Fin L, fieldRow B 2 evenModeQuot l β * swirlQuotFunD l θ :=
    FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ (fun (l : Fin L) θ ↦ swirlQuotFun l θ)
      (fun (l : Fin L) θ ↦ swirlQuotFunD l θ) hX
      (fun l θ ↦ hasDerivAt_swirlQuotFun l θ)
  have hDD : (swirlDivSinβθ B.velocityTrig).dθ.dθ.eval β θ =
      ∑ l : Fin L, fieldRow B 2 evenModeQuot l β * swirlQuotFunDD l θ :=
    FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ (fun (l : Fin L) θ ↦ swirlQuotFunD l θ)
      (fun (l : Fin L) θ ↦ swirlQuotFunDD l θ) hD
      (fun l θ ↦ hasDerivAt_swirlQuotFunD l θ) β θ
  rw [hX, hD, hDD]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [laurentSin_evenSwirlLapLaurent, ← swirlLap_identity]
  ring

end NavierStokes.Nonuniqueness.EvenResidual
