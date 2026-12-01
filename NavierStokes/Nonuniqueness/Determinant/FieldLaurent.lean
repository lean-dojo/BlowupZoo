/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.RowForms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.ResidualNodeFormulas
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.TrigOperators
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.AngularEigenfunction
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentProduct

/-!
# The residual tables of an odd field at a fixed `β`: second derivatives and the angular Laplacian

The second `β` derivatives of the velocity tables of an odd field are combinations of the
angular functions with the row coefficients of the modes `-(2m+1)² cos ((2m+1)β)`
(`cosModeDeriv2`, `eval_dβ_dβ_velocityTrig_zero` and its companions). The angular functions
satisfy the spherical equation `(sin θ P_l)' = μ_l sin θ S_l` with `P_l' = -S_l`, so the
numerators `N_k` of the angular Laplacian are diagonal in the angular index for the radial and
polar components:
`N_0 = -∑_l ((μ_l + 2) R_l + 2 μ_l Π_l) S_l` and `N_1 = -∑_l (μ_l Π_l + 2 R_l) P_l`, with the
radial and polar row coefficients `R_l`, `Π_l` (`eval_numerator_zero`, `eval_numerator_one`).
The azimuthal numerator is the combination `∑_l W_l η_l` of the swirl coefficients with the
explicit sine series `η_l` (`swirlLapLaurent`, `eval_numerator_two`), and the swirl quotient
`U_2 / sin θ` is `∑_l W_l D_l` with `D_l = 2 ∑_{k ≤ l} cos ((2k+1)θ)` (`eval_swirlQuotient`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset FiniteRank FiniteRank.OddCoefficients
open NavierStokes.SpectralProfile.Eigenpair (scalarAngularBasis polarAngularBasis
  angularEigenvalue angularConversion hasDerivAt_angularFlux hasDerivAt_scalarAngularBasis)
open NavierStokes.SpectralProfile.CompactifiedTrig (angularLaplacianNumerator radialDθDivSinθ
  polarDivSinθ swirlDivSinθ OriginSupported eval_angularLaplacianNumerator_zero
  eval_angularLaplacianNumerator_one eval_angularLaplacianNumerator_two)

variable {M L : ℕ} (B : OddCoefficients M L)

/-! ### Second derivatives in `β` -/

/-- The second derivatives `-(2m+1)² cos ((2m+1)β)` of the odd cosine modes. -/
def cosModeDeriv2 (m : ℕ) (β : ℝ) : ℝ :=
  -(2 * (m : ℝ) + 1) ^ 2 * Real.cos ((2 * (m : ℝ) + 1) * β)

/-- The derivative of an odd cosine mode's first derivative is its negative squared frequency times
the original cosine. -/
theorem hasDerivAt_cosModeDeriv (m : ℕ) (β : ℝ) :
    HasDerivAt (cosModeDeriv m) (cosModeDeriv2 m β) β := by
  have h := (((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 1)).sin).const_mul
    (-(2 * (m : ℝ) + 1))
  rw [show cosModeDeriv m = fun x ↦ -(2 * (m : ℝ) + 1) * Real.sin ((2 * (m : ℝ) + 1) * id x)
    from rfl]
  convert h using 1
  simp only [cosModeDeriv2, id_eq]
  ring

/-- Differentiating an odd radial mode combination replaces both constituent first derivatives by
second derivatives, including the special angular column zero. -/
theorem hasDerivAt_oddModeOf_cosModeDeriv (l m : ℕ) (β : ℝ) :
    HasDerivAt (oddModeOf cosModeDeriv l m) (oddModeOf cosModeDeriv2 l m β) β := by
  unfold oddModeOf
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte]
    exact hasDerivAt_cosModeDeriv m β
  · simp only [hl, ↓reduceIte]
    exact (hasDerivAt_cosModeDeriv m β).sub (hasDerivAt_cosModeDeriv (m + 1) β)

/-- The β derivative of a radial derivative row is its row of second-derivative modes, with the
stored radial coefficients unchanged. -/
theorem hasDerivAt_radialRowOf_deriv (l : Fin L) (β : ℝ) :
    HasDerivAt (B.radialRowOf cosModeDeriv l) (B.radialRowOf cosModeDeriv2 l β) β := by
  unfold radialRowOf
  exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_oddModeOf_cosModeDeriv l m β).const_mul _

/-- The β derivative of a polar derivative row is its row of second-derivative modes, preserving the
overwritten-polar coefficients. -/
theorem hasDerivAt_polarRowOf_deriv (l : Fin L) (β : ℝ) :
    HasDerivAt (B.polarRowOf cosModeDeriv l) (B.polarRowOf cosModeDeriv2 l β) β := by
  unfold polarRowOf
  exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_oddModeOf_cosModeDeriv l m β).const_mul _

/-- The β derivative of a swirl derivative row is its row of second-derivative modes, using the
swirl difference convention. -/
theorem hasDerivAt_swirlRowOf_deriv (l : Fin L) (β : ℝ) :
    HasDerivAt (B.swirlRowOf cosModeDeriv l) (B.swirlRowOf cosModeDeriv2 l β) β := by
  unfold swirlRowOf
  exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_oddModeOf_cosModeDeriv 1 m β).const_mul _

/-- The second β derivative of radial velocity separates into second-derivative radial rows times
the original scalar angular functions. -/
theorem eval_dβ_dβ_velocityTrig_zero (β θ : ℝ) :
    (B.velocityTrig 0).dβ.dβ.eval β θ =
      ∑ l : Fin L, B.radialRowOf cosModeDeriv2 l β * scalarAngularBasis L l θ :=
  eval_dβ_of_eq_sum _ _ _ _ _ B.eval_dβ_velocityTrig_zero
    (fun l β ↦ hasDerivAt_radialRowOf_deriv B l β) β θ

/-- The second β derivative of polar velocity separates into second-derivative polar rows times the
original polar angular functions. -/
theorem eval_dβ_dβ_velocityTrig_one (β θ : ℝ) :
    (B.velocityTrig 1).dβ.dβ.eval β θ =
      ∑ l : Fin L, B.polarRowOf cosModeDeriv2 l β * polarAngularBasis L l θ :=
  eval_dβ_of_eq_sum _ _ _ _ _ B.eval_dβ_velocityTrig_one
    (fun l β ↦ hasDerivAt_polarRowOf_deriv B l β) β θ

/-- The second β derivative of swirl velocity separates into second-derivative swirl rows times the
even angular sine modes. -/
theorem eval_dβ_dβ_velocityTrig_two (β θ : ℝ) :
    (B.velocityTrig 2).dβ.dβ.eval β θ =
      ∑ l : Fin L, B.swirlRowOf cosModeDeriv2 l β * Real.sin ((2 * (l : ℝ) + 2) * θ) :=
  eval_dβ_of_eq_sum _ _ _ _ _ B.eval_dβ_velocityTrig_two
    (fun l β ↦ hasDerivAt_swirlRowOf_deriv B l β) β θ

/-! ### The spherical equation of the angular functions -/

/-- The coefficients of the second `θ` derivative of `polarAngularBasis L l`. -/
def polarDeriv2Laurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin L, sinLaurent (2 * L) (2 * j + 1)
    (-(2 * (j : ℝ) + 1) ^ 3 * angularConversion L l j) i

/-- The second angular derivative of the polar basis is synthesized by odd sine coefficients
weighted by the negative cube of their frequencies. -/
theorem laurentSin_polarDeriv2Laurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (polarDeriv2Laurent L l) θ =
      ∑ j : Fin L, -(2 * (j : ℝ) + 1) ^ 3 * angularConversion L l j *
        Real.sin ((2 * (j : ℝ) + 1) * θ) := by
  rw [show polarDeriv2Laurent L l = fun i ↦ ∑ j : Fin L, sinLaurent (2 * L) (2 * j + 1)
      (-(2 * (j : ℝ) + 1) ^ 3 * angularConversion L l j) i from rfl, laurentSin_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [laurentSin_sinLaurent (by omega)]
  push_cast
  ring_nf

/-- Differentiating the polar derivative cosine series gives the second-derivative sine row,
preserving its finite frequency window. -/
theorem hasDerivAt_polarDeriv (l : Fin L) (θ : ℝ) :
    HasDerivAt (fun t ↦ laurentCos (2 * L) (polarDerivLaurent L l) t)
      (laurentSin (2 * L) (polarDeriv2Laurent L l) θ) θ := by
  simp only [laurentCos_polarDerivLaurent, laurentSin_polarDeriv2Laurent]
  have h := HasDerivAt.sum (u := univ) (fun (j : Fin L) _ ↦
    (((hasDerivAt_id θ).const_mul (2 * (j : ℝ) + 1)).cos.const_mul
      ((2 * (j : ℝ) + 1) ^ 2 * (angularConversion L l j : ℝ))))
  convert h using 1
  · ext t
    simp only [Finset.sum_apply, id_eq]
  · refine sum_congr rfl fun j _ ↦ ?_
    simp only [id_eq]
    ring

/-- `cos θ P_l + sin θ P_l' = μ_l sin θ S_l`. -/
theorem polar_flux (l : Fin L) (θ : ℝ) :
    Real.cos θ * polarAngularBasis L l θ +
        Real.sin θ * laurentCos (2 * L) (polarDerivLaurent L l) θ =
      angularEigenvalue l * Real.sin θ * scalarAngularBasis L l θ :=
  ((Real.hasDerivAt_sin θ).fun_mul (hasDerivAt_polarAngularBasis l θ)).unique
    (hasDerivAt_angularFlux L l θ)

/-- `sin² θ P_l'' + sin θ cos θ P_l' - P_l = -μ_l sin² θ P_l`. -/
theorem polar_second (l : Fin L) (θ : ℝ) :
    Real.sin θ ^ 2 * laurentSin (2 * L) (polarDeriv2Laurent L l) θ +
        Real.sin θ * Real.cos θ * laurentCos (2 * L) (polarDerivLaurent L l) θ -
        polarAngularBasis L l θ =
      -(angularEigenvalue l * Real.sin θ ^ 2 * polarAngularBasis L l θ) := by
  have hF : (fun t ↦ Real.cos t * polarAngularBasis L l t +
      Real.sin t * laurentCos (2 * L) (polarDerivLaurent L l) t) =
      fun t ↦ angularEigenvalue l * Real.sin t * scalarAngularBasis L l t :=
    funext fun t ↦ polar_flux l t
  have h1 := ((Real.hasDerivAt_cos θ).fun_mul (hasDerivAt_polarAngularBasis l θ)).fun_add
    ((Real.hasDerivAt_sin θ).fun_mul (hasDerivAt_polarDeriv l θ))
  have h2 := ((Real.hasDerivAt_sin θ).const_mul (angularEigenvalue l)).fun_mul
    (hasDerivAt_scalarAngularBasis L l θ)
  rw [hF] at h1
  have e := h1.unique h2
  have flux := polar_flux l θ
  have hs := Real.sin_sq_add_cos_sq θ
  set P := polarAngularBasis L l θ
  set P' := laurentCos (2 * L) (polarDerivLaurent L l) θ
  set P'' := laurentSin (2 * L) (polarDeriv2Laurent L l) θ
  set S := scalarAngularBasis L l θ
  set μ := angularEigenvalue l
  have e' : -Real.sin θ * P + Real.cos θ * P' + (Real.cos θ * P' + Real.sin θ * P'') =
      μ * Real.cos θ * S + μ * Real.sin θ * -P := by linarith
  linear_combination Real.sin θ * e' - Real.cos θ * flux + P * hs

/-! ### `θ` derivatives and quotients of the velocity tables -/

/-- The second angular derivative of radial velocity combines its radial rows with the negative
polar-derivative cosine series. -/
theorem eval_dθ_dθ_velocityTrig_zero (β θ : ℝ) :
    (B.velocityTrig 0).dθ.dθ.eval β θ =
      ∑ l : Fin L, B.radialRowOf cosMode l β * -laurentCos (2 * L) (polarDerivLaurent L l) θ :=
  eval_dθ_of_eq_sum _ _ _ (fun l θ ↦ -polarAngularBasis L l θ) _ B.eval_dθ_velocityTrig_zero
    (fun l θ ↦ (hasDerivAt_polarAngularBasis l θ).neg) β θ

/-- The second angular derivative of polar velocity combines its polar rows with the
second-derivative angular sine series. -/
theorem eval_dθ_dθ_velocityTrig_one (β θ : ℝ) :
    (B.velocityTrig 1).dθ.dθ.eval β θ =
      ∑ l : Fin L, B.polarRowOf cosMode l β * laurentSin (2 * L) (polarDeriv2Laurent L l) θ :=
  eval_dθ_of_eq_sum _ _ _ _ _ B.eval_dθ_velocityTrig_one (fun l θ ↦ hasDerivAt_polarDeriv l θ) β θ

private theorem continuous_scalarAngularBasis (l : Fin L) :
    Continuous (scalarAngularBasis L l) := by
  unfold scalarAngularBasis; fun_prop

private theorem continuous_polarAngularBasis (l : Fin L) : Continuous (polarAngularBasis L l) := by
  unfold polarAngularBasis; fun_prop

private theorem continuous_polarDeriv (l : Fin L) :
    Continuous fun θ ↦ laurentCos (2 * L) (polarDerivLaurent L l) θ :=
  continuous_laurentCos _ _

/-- `cos θ · ∂_θ U_0 / sin θ = -∑_l R_l (μ_l S_l - P_l')`. -/
theorem cos_mul_radialQuotient (β θ : ℝ) :
    Real.cos θ * (radialDθDivSinθ B.velocityTrig).eval β θ =
      -∑ l : Fin L, B.radialRowOf cosMode l β * (angularEigenvalue l * scalarAngularBasis L l θ -
        laurentCos (2 * L) (polarDerivLaurent L l) θ) := by
  have hU := B.velocityTrig_originSupported
  have hcont : Continuous fun θ ↦ -∑ l : Fin L, B.radialRowOf cosMode l β *
      (angularEigenvalue l * scalarAngularBasis L l θ -
        laurentCos (2 * L) (polarDerivLaurent L l) θ) :=
    (continuous_finsetSum _ fun l _ ↦ continuous_const.mul ((continuous_const.mul
      (continuous_scalarAngularBasis l)).sub (continuous_polarDeriv l))).neg
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    (Real.continuous_cos.mul ((radialDθDivSinθ B.velocityTrig).continuous_eval_θ β)) hcont
    fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  refine mul_right_cancel₀ hθ ?_
  rw [Pi.mul_apply, mul_assoc, hU.eval_radialDθDivSinθ_mul_sin, B.eval_dθ_velocityTrig_zero,
    mul_sum,
    neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  have := polar_flux l θ
  linear_combination (-(B.radialRowOf cosMode l β)) * this

/-- `cos θ · U_1 / sin θ = ∑_l Π_l (μ_l S_l - P_l')`. -/
theorem cos_mul_polarQuotient (β θ : ℝ) :
    Real.cos θ * (polarDivSinθ B.velocityTrig).eval β θ =
      ∑ l : Fin L, B.polarRowOf cosMode l β * (angularEigenvalue l * scalarAngularBasis L l θ -
        laurentCos (2 * L) (polarDerivLaurent L l) θ) := by
  have hU := B.velocityTrig_originSupported
  have hcont : Continuous fun θ ↦ ∑ l : Fin L, B.polarRowOf cosMode l β *
      (angularEigenvalue l * scalarAngularBasis L l θ -
        laurentCos (2 * L) (polarDerivLaurent L l) θ) :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul ((continuous_const.mul
      (continuous_scalarAngularBasis l)).sub (continuous_polarDeriv l))
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    (Real.continuous_cos.mul ((polarDivSinθ B.velocityTrig).continuous_eval_θ β)) hcont
    fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  refine mul_right_cancel₀ hθ ?_
  rw [Pi.mul_apply, mul_assoc, hU.eval_polarDivSinθ_mul_sin, B.eval_velocityTrig_one, mul_sum,
    sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  have := polar_flux l θ
  linear_combination (B.polarRowOf cosMode l β) * this

/-- **The radial numerator** `N_0 = -∑_l ((μ_l + 2) R_l + 2 μ_l Π_l) S_l`. -/
theorem eval_numerator_zero (β θ : ℝ) :
    (angularLaplacianNumerator B.velocityTrig 0).eval β θ =
      ∑ l : Fin L, -((angularEigenvalue l + 2) * B.radialRowOf cosMode l β +
        2 * angularEigenvalue l * B.polarRowOf cosMode l β) * scalarAngularBasis L l θ := by
  have hU := B.velocityTrig_originSupported
  have h1 := eval_dθ_mul_sin_θ hU.eval_radialDθDivSinθ_mul_sin β θ
  have h2 := eval_dθ_mul_sin_θ hU.eval_polarDivSinθ_mul_sin β θ
  have c1 := cos_mul_radialQuotient B β θ
  have c2 := cos_mul_polarQuotient B β θ
  have e : (angularLaplacianNumerator B.velocityTrig 0).eval β θ =
      Real.cos θ * (radialDθDivSinθ B.velocityTrig).eval β θ -
        2 * (Real.cos θ * (polarDivSinθ B.velocityTrig).eval β θ) +
        (B.velocityTrig 0).dθ.dθ.eval β θ - 2 * (B.velocityTrig 1).dθ.eval β θ -
        2 * (B.velocityTrig 0).eval β θ := by
    rw [eval_angularLaplacianNumerator_zero]
    linear_combination h1 - 2 * h2
  rw [e, c1, c2, eval_dθ_dθ_velocityTrig_zero B, B.eval_dθ_velocityTrig_one,
    B.eval_velocityTrig_zero, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **The polar numerator** `N_1 = -∑_l (μ_l Π_l + 2 R_l) P_l`. -/
theorem eval_numerator_one (β θ : ℝ) :
    (angularLaplacianNumerator B.velocityTrig 1).eval β θ =
      ∑ l : Fin L, -(angularEigenvalue l * B.polarRowOf cosMode l β +
        2 * B.radialRowOf cosMode l β) * polarAngularBasis L l θ := by
  have hU := B.velocityTrig_originSupported
  have hcont : Continuous fun θ ↦ ∑ l : Fin L, -(angularEigenvalue l * B.polarRowOf cosMode l β +
      2 * B.radialRowOf cosMode l β) * polarAngularBasis L l θ :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_polarAngularBasis l)
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    ((angularLaplacianNumerator B.velocityTrig 1).continuous_eval_θ β) hcont
    fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  have hs2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ
  refine mul_left_cancel₀ hs2 ?_
  have hX := hU.eval_polarDivSinθ_mul_sin β θ
  have h2 := eval_dθ_mul_sin_θ hU.eval_polarDivSinθ_mul_sin β θ
  have h2' := eval_dθ_dθ_mul_sin_θ hU.eval_polarDivSinθ_mul_sin β θ
  have hsec : ∑ l : Fin L, B.polarRowOf cosMode l β *
      (Real.sin θ ^ 2 * laurentSin (2 * L) (polarDeriv2Laurent L l) θ +
        Real.sin θ * Real.cos θ * laurentCos (2 * L) (polarDerivLaurent L l) θ -
        polarAngularBasis L l θ) = ∑ l : Fin L, B.polarRowOf cosMode l β *
      -(angularEigenvalue l * Real.sin θ ^ 2 * polarAngularBasis L l θ) :=
    sum_congr rfl fun l _ ↦ by rw [polar_second l θ]
  have hU1 := B.eval_velocityTrig_one β θ
  have hdU1 := B.eval_dθ_velocityTrig_one β θ
  have hddU1 := eval_dθ_dθ_velocityTrig_one B β θ
  have hdU0 := B.eval_dθ_velocityTrig_zero β θ
  have hsum1 : ∑ l : Fin L, B.polarRowOf cosMode l β *
      (Real.sin θ ^ 2 * laurentSin (2 * L) (polarDeriv2Laurent L l) θ +
        Real.sin θ * Real.cos θ * laurentCos (2 * L) (polarDerivLaurent L l) θ -
        polarAngularBasis L l θ) = Real.sin θ ^ 2 * (B.velocityTrig 1).dθ.dθ.eval β θ +
      Real.sin θ * Real.cos θ * (B.velocityTrig 1).dθ.eval β θ -
      (B.velocityTrig 1).eval β θ := by
    rw [hU1, hdU1, hddU1, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have hsum2 : Real.sin θ ^ 2 * ∑ l : Fin L, -(angularEigenvalue l * B.polarRowOf cosMode l β +
      2 * B.radialRowOf cosMode l β) * polarAngularBasis L l θ =
      ∑ l : Fin L, B.polarRowOf cosMode l β *
        -(angularEigenvalue l * Real.sin θ ^ 2 * polarAngularBasis L l θ) +
      2 * Real.sin θ ^ 2 * (B.velocityTrig 0).dθ.eval β θ := by
    rw [hdU0, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [eval_angularLaplacianNumerator_one, hsum2, ← hsec, hsum1]
  linear_combination Real.sin θ ^ 2 * h2' + Real.sin θ * Real.cos θ * h2 - hX -
    Real.sin θ * (polarDivSinθ B.velocityTrig).eval β θ * Real.sin_sq_add_cos_sq θ

/-! ### The swirl quotient and the azimuthal numerator -/

/-- `sin ((2l+2)θ) / sin θ = 2 ∑_{k ≤ l} cos ((2k+1)θ)`. -/
def swirlQuot (l : ℕ) (θ : ℝ) : ℝ := ∑ k ∈ range (l + 1), 2 * Real.cos ((2 * (k : ℝ) + 1) * θ)

/-- Its derivative. -/
def swirlQuotD (l : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range (l + 1), -(2 * (2 * (k : ℝ) + 1)) * Real.sin ((2 * (k : ℝ) + 1) * θ)

/-- Its second derivative. -/
def swirlQuotDD (l : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range (l + 1), -(2 * (2 * (k : ℝ) + 1) ^ 2) * Real.cos ((2 * (k : ℝ) + 1) * θ)

/-- The regularized swirl quotient differentiates term by term into its finite frequency-weighted
odd sine sum, at every angle including the poles. -/
theorem hasDerivAt_swirlQuot (l : ℕ) (θ : ℝ) : HasDerivAt (swirlQuot l) (swirlQuotD l θ) θ := by
  have h := HasDerivAt.sum (u := range (l + 1)) (fun (k : ℕ) _ ↦
    (((hasDerivAt_id θ).const_mul (2 * (k : ℝ) + 1)).cos.const_mul 2))
  convert h using 1
  · ext t; simp only [swirlQuot, Finset.sum_apply, id_eq]
  · refine sum_congr rfl fun k _ ↦ ?_; simp only [id_eq]; ring

/-- The first derivative of the regularized swirl quotient differentiates into the negative
squared-frequency cosine sum. -/
theorem hasDerivAt_swirlQuotD (l : ℕ) (θ : ℝ) :
    HasDerivAt (swirlQuotD l) (swirlQuotDD l θ) θ := by
  have h := HasDerivAt.sum (u := range (l + 1)) (fun (k : ℕ) _ ↦
    (((hasDerivAt_id θ).const_mul (2 * (k : ℝ) + 1)).sin.const_mul (-(2 * (2 * (k : ℝ) + 1)))))
  convert h using 1
  · ext t; simp only [swirlQuotD, Finset.sum_apply, id_eq]
  · refine sum_congr rfl fun k _ ↦ ?_; simp only [id_eq]; ring

private theorem continuous_swirlQuot (l : ℕ) : Continuous (swirlQuot l) := by
  unfold swirlQuot; fun_prop

/-- **The swirl quotient** `U_2 / sin θ = ∑_l W_l D_l`. -/
theorem eval_swirlQuotient (β θ : ℝ) :
    (swirlDivSinθ B.velocityTrig).eval β θ =
      ∑ l : Fin L, B.swirlRowOf cosMode l β * swirlQuot l θ := by
  have hU := B.velocityTrig_originSupported
  have hcont : Continuous fun θ ↦ ∑ l : Fin L, B.swirlRowOf cosMode l β * swirlQuot l θ :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_swirlQuot l)
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    ((swirlDivSinθ B.velocityTrig).continuous_eval_θ β) hcont
    fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  refine mul_right_cancel₀ hθ ?_
  rw [hU.eval_swirlDivSinθ_mul_sin, B.eval_velocityTrig_two, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_assoc, swirlQuot, ← mul_sum, ← two_mul_sin_mul_sum_cos]
  ring

/-- The angular derivative of the field's regularized swirl quotient is the same swirl radial
combination applied to the quotient derivative modes. -/
theorem eval_dθ_swirlQuotient (β θ : ℝ) :
    (swirlDivSinθ B.velocityTrig).dθ.eval β θ =
      ∑ l : Fin L, B.swirlRowOf cosMode l β * swirlQuotD l θ :=
  eval_dθ_of_eq_sum _ _ _ _ _ (eval_swirlQuotient B) (fun l θ ↦ hasDerivAt_swirlQuot l θ) β θ

/-- The second angular derivative of the regularized swirl quotient uses the quotient second
derivatives with unchanged swirl radial rows. -/
theorem eval_dθ_dθ_swirlQuotient (β θ : ℝ) :
    (swirlDivSinθ B.velocityTrig).dθ.dθ.eval β θ =
      ∑ l : Fin L, B.swirlRowOf cosMode l β * swirlQuotDD l θ :=
  eval_dθ_of_eq_sum _ _ _ _ _ (eval_dθ_swirlQuotient B) (fun l θ ↦ hasDerivAt_swirlQuotD l θ) β θ

/-- The coefficients of the azimuthal numerator of the mode `l`:
`∑_{k ≤ l} -(2k+2)(2k+3) sin ((2k+2)θ) + 2k(2k-1) sin (2kθ)`. -/
def swirlLapLaurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ k ∈ range (l + 1), (sinLaurent (2 * L) (2 * k + 2) (-((2 * (k : ℝ) + 2) * (2 * k + 3))) i +
    sinLaurent (2 * L) (2 * k) (2 * (k : ℝ) * (2 * k - 1)) i)

/-- The explicit swirl Laplacian sine row synthesizes the combination of the regularized quotient
and its first two derivatives required by the azimuthal numerator. -/
theorem laurentSin_swirlLapLaurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (swirlLapLaurent L l) θ =
      -2 * Real.sin θ * swirlQuot l θ + 3 * Real.cos θ * swirlQuotD l θ +
        Real.sin θ * swirlQuotDD l θ := by
  rw [show swirlLapLaurent L l = fun i ↦ ∑ k ∈ range (l + 1),
      (sinLaurent (2 * L) (2 * k + 2) (-((2 * (k : ℝ) + 2) * (2 * k + 3))) i +
        sinLaurent (2 * L) (2 * k) (2 * (k : ℝ) * (2 * k - 1)) i) from rfl, laurentSin_sum,
    swirlQuot, swirlQuotD, swirlQuotDD, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  have hl := l.isLt
  rw [show (fun i ↦ sinLaurent (2 * L) (2 * k + 2) (-((2 * (k : ℝ) + 2) * (2 * k + 3))) i +
      sinLaurent (2 * L) (2 * k) (2 * (k : ℝ) * (2 * k - 1)) i) =
      sinLaurent (2 * L) (2 * k + 2) (-((2 * (k : ℝ) + 2) * (2 * k + 3))) +
        sinLaurent (2 * L) (2 * k) (2 * (k : ℝ) * (2 * k - 1)) from rfl,
    laurentSin_add, laurentSin_sinLaurent (by omega), laurentSin_sinLaurent (by omega)]
  set f : ℝ := 2 * (k : ℝ) + 1
  have e1 : ((2 * k + 2 : ℕ) : ℝ) * θ = f * θ + θ := by simp only [f]; push_cast; ring
  have e2 : ((2 * k : ℕ) : ℝ) * θ = f * θ - θ := by simp only [f]; push_cast; ring
  rw [e1, e2, Real.sin_add, Real.sin_sub]
  simp only [f]
  ring

/-- **The azimuthal numerator** `N_2 = ∑_l W_l η_l`. -/
theorem eval_numerator_two (β θ : ℝ) :
    (angularLaplacianNumerator B.velocityTrig 2).eval β θ =
      ∑ l : Fin L, B.swirlRowOf cosMode l β * laurentSin (2 * L) (swirlLapLaurent L l) θ := by
  rw [eval_angularLaplacianNumerator_two, eval_swirlQuotient B, eval_dθ_swirlQuotient B,
    eval_dθ_dθ_swirlQuotient B, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [laurentSin_swirlLapLaurent]
  ring

/-! ### Rows of the swirl quotient and the azimuthal numerator -/

/-- The coefficients of `swirlQuot l`. -/
def swirlDivLaurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ k ∈ range (l + 1), cosLaurent (2 * L) (2 * k + 1) 2 i

/-- The odd-cosine quotient coefficient row synthesizes the regularized even-sine swirl quotient
without dividing by `sin θ`. -/
theorem laurentCos_swirlDivLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (swirlDivLaurent L l) θ = swirlQuot l θ := by
  rw [show swirlDivLaurent L l = fun i ↦ ∑ k ∈ range (l + 1),
    cosLaurent (2 * L) (2 * k + 1) 2 i from rfl, laurentCos_sum, swirlQuot]
  refine sum_congr rfl fun k hk ↦ ?_
  have := mem_range.mp hk
  have hl := l.isLt
  rw [laurentCos_cosLaurent (by omega)]
  push_cast
  ring_nf

/-- The swirl quotient coefficient row is symmetric about `2*L`, matching its cosine synthesis. -/
theorem isLaurentSymm_swirlDivLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (swirlDivLaurent L l) :=
  isLaurentSymm_sum _ fun _ _ ↦ isLaurentSymm_cosLaurent _ _ _

/-- The swirl quotient row is supported at odd positions, hence at odd centered angular frequencies.
-/
theorem hasLaurentParity_swirlDivLaurent (l : Fin L) :
    HasLaurentParity 1 (swirlDivLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_cosLaurent_of (by omega) _

/-- The azimuthal Laplacian numerator row is antisymmetric about `2*L`, matching its sine synthesis.
-/
theorem isLaurentAnti_swirlLapLaurent (l : Fin L) :
    IsLaurentAnti (2 * L) (swirlLapLaurent L l) :=
  isLaurentAnti_sum _ fun _ _ ↦
    (isLaurentAnti_sinLaurent _ _ _).add (isLaurentAnti_sinLaurent _ _ _)

/-- The azimuthal Laplacian numerator row is supported at even positions, matching the even
frequencies of its neighboring-mode formula. -/
theorem hasLaurentParity_swirlLapLaurent (l : Fin L) :
    HasLaurentParity 0 (swirlLapLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ (hasLaurentParity_sinLaurent_of (by omega) _).add
    (hasLaurentParity_sinLaurent_of (by omega) _)

end NavierStokes.Nonuniqueness.Determinant
