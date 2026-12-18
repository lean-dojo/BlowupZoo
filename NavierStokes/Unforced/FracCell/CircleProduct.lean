/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.SharpCircleBound
public import PDE.Analysis.Fourier.Series
public import PDE.Analysis.LinearAlgebra.Matrix
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Inequalities.Composite

/-!
# Fourier coefficients of products on a circle, and the bound of a band pairing

## Motivation

At a point `(r, z)` of a cell the fields are functions of the angle, and the cell form is
written in their Fourier coefficients at the frequencies `n m`, where `m` is the order of the
symmetry class. The coupling with the model multiplies these functions by bounded coefficient
functions. This module provides the facts on Fourier series that the sharp bound on a circle
uses: the coefficients of a product, the identity of Parseval, and a bound for a quadratic
form in the coefficients by the pointwise supremum of its symbol. It serves the analogue with
fractional dissipation, and the cell layer of the unforced chain reaches it too
(question `unforced`).

## The idea

On a circle of length `T`, for a bounded measurable `F` and a square integrable `Y`, the
coefficient of the product is the convolution of the coefficients:
`(F Y)^(j) = ∑_i F^(j - i) Y^(i)`. For two square integrable functions,
`∑_j conj (X^(j)) Z^(j) = ∫ conj X · Z`. A sequence `x` with `∑ |x_n|² < ∞` is lifted to the
square integrable function with the coefficient `x_n` at the frequency `n m` and zero at the
other frequencies (`lift`). With these, a pairing of the form
`∑_{n, n'} conj (ω_n) · F^((n - n') m) · ω_{n'}`, for a matrix of real bounded functions `F_ab`,
is the integral of `conj Ω · F Ω` for the lifted vector function `Ω`. If the matrix `F(t)` is at
most `λ` as a quadratic form at every point `t`, the real part of the pairing is at most
`λ ∑_n |ω_n|²`. The last lemmas identify the angular modes of a matrix field in the cylindrical
frame with Fourier coefficients on the circle of length `2π`.

## Main results

* **definition** `Breakdown.CellCert.CellAnalysis.CircleProduct.spread`,
  `Breakdown.CellCert.CellAnalysis.CircleProduct.lift`: the sequence equal to `x (j / m)` at the
  multiples `j` of `m` and zero elsewhere, and the function in `L²` with these coefficients;
  `Breakdown.CellCert.CellAnalysis.CircleProduct.lift_sq` gives `∫ |lift x|² = ∑_n |x_n|²`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CircleProduct.inner_hasSum`,
  `Breakdown.CellCert.CellAnalysis.CircleProduct.outer_hasSum`: the two series above for a
  lifted sequence, with the frequencies restricted to the multiples of `m`.
* **definition** `Breakdown.CellCert.CellAnalysis.CircleProduct.bandPairing`:
  `bandPairing F ω n n' = ∑_a conj (ω n a) · ∑_b (F a b)^((n - n') m) · ω n' b`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CircleProduct.bandPairing_bound`: for `m ≥ 1`,
  a matrix `F` of measurable, bounded, real valued functions with
  `∑_{a,b} u_a F_ab(t) u_b ≤ λ ∑_a u_a²` for all `t` and all real `u`, and `ω` with square summable
  components: the series over `n'` and the double series are summable, and the real part of
  `∑_n ∑_{n'} bandPairing F ω n n'` is at most `λ ∑_n ∑_a ‖ω n a‖²`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CircleProduct.mode_coeff`:
  `modeMat m β G r z a b` is the Fourier coefficient of index `β m` of
  `θ ↦ frameMat θ (G (cylPoint r θ z)) a b` on the circle of length `2π`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CircleProduct.frame_quad`,
  `Breakdown.CellCert.CellAnalysis.CircleProduct.frame_sq`: with `U = ∑_a u_a e_a(θ)`,
  `∑_{a,b} u_a · frameMat θ M a b · u_b = ⟨M U, U⟩` and `‖U‖² = ∑_a u_a²`.

The other 14 public declarations are steps: the inner product of `L²` of the circle as an
integral, the coefficients as inner products with the Fourier basis, properties of `spread`,
a quadratic form on complex vectors, and the orthonormality of the frame.

## Relations

The module imports `NavierStokes.Unforced.FracCell.SharpCircleBound` and uses the Fourier
series of Mathlib on `AddCircle`. Its lemmas are used by
`NavierStokes.Unforced.FracCell.SharpCircleStrain` and
`NavierStokes.Unforced.FracCell.SharpCircleWave`.

The module uses the shared lemmas `PDE.Analysis.hasSum_fourierCoeff_mul_of_bounded` and
`PDE.Analysis.hasSum_conj_mul_fourierCoeff` of `PDE.Analysis.Fourier.Series`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory ComplexConjugate Real

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.CircleProduct

variable {T : ℝ} [hT : Fact (0 < T)]

def spread (m : ℕ) (x : ℤ → ℂ) (j : ℤ) : ℂ := if (m : ℤ) ∣ j then x (j / m) else 0

theorem spread_mul {m : ℕ} (hm : 1 ≤ m) (x : ℤ → ℂ) (n : ℤ) : spread m x (n * m) = x n := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simp [spread, Int.mul_ediv_cancel _ hm0]

theorem spread_off (m : ℕ) (x : ℤ → ℂ) (j : ℤ) (hj : j ∉ Set.range (fun n : ℤ => n * (m : ℤ))) :
    spread m x j = 0 := by
  unfold spread
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    exact absurd ⟨n, by rw [hn]; ring⟩ hj
  · rfl

theorem spread_sq_summable {m : ℕ} (hm : 1 ≤ m) (x : ℤ → ℂ) (hx : Summable (fun n => ‖x n‖ ^ 2)) :
    Summable (fun j => ‖spread m x j‖ ^ 2) := by
  refine ((int_mul_natCast_injective hm).summable_iff (fun j hj => ?_)).1 ?_
  · simp [spread_off m x j hj]
  · refine hx.congr (fun n => ?_)
    simp only [Function.comp_apply, spread_mul hm]

theorem spread_memℓp {m : ℕ} (hm : 1 ≤ m) (x : ℤ → ℂ) (hx : Summable (fun n => ‖x n‖ ^ 2)) :
    Memℓp (spread m x) 2 := by
  refine (memℓp_gen_iff (by norm_num)).2 ?_
  refine (spread_sq_summable hm x hx).congr (fun j => ?_)
  simp only [ENNReal.toReal_ofNat]
  exact (Real.rpow_natCast _ 2).symm

def lift {m : ℕ} (hm : 1 ≤ m) (x : ℤ → ℂ) (hx : Summable (fun n => ‖x n‖ ^ 2)) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
  AddCircle.fourierBasis.repr.symm ⟨spread m x, spread_memℓp hm x hx⟩

theorem lift_coeff {m : ℕ} (hm : 1 ≤ m) (x : ℤ → ℂ) (hx : Summable (fun n => ‖x n‖ ^ 2)) (j : ℤ) :
    AddCircle.fourierCoeff (lift (T := T) hm x hx) j = spread m x j := by
  rw [← AddCircle.fourierBasis_repr, lift, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem lift_coeff_mul {m : ℕ} (hm : 1 ≤ m) (x : ℤ → ℂ) (hx : Summable (fun n => ‖x n‖ ^ 2)) (n : ℤ) :
    AddCircle.fourierCoeff (lift (T := T) hm x hx) (n * m) = x n := by
  rw [lift_coeff, spread_mul hm]

theorem lift_sq {m : ℕ} (hm : 1 ≤ m) (x : ℤ → ℂ) (hx : Summable (fun n => ‖x n‖ ^ 2)) :
    ∫ t, ‖lift (T := T) hm x hx t‖ ^ 2 ∂AddCircle.haarAddCircle = ∑' n, ‖x n‖ ^ 2 := by
  rw [← tsum_sq_fourierCoeff]
  simp only [lift_coeff]
  rw [← (int_mul_natCast_injective hm).tsum_eq (fun j hj => ?_)]
  · simp only [spread_mul hm]
  · simp only [Function.mem_support] at hj
    by_contra h
    exact hj (by rw [spread_off m x j h, norm_zero]; norm_num)

theorem inner_hasSum {m : ℕ} (hm : 1 ≤ m) (F : AddCircle T → ℂ) (hF : AEStronglyMeasurable F AddCircle.haarAddCircle)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C) (y : ℤ → ℂ) (hy : Summable (fun n => ‖y n‖ ^ 2)) (n : ℤ) :
    HasSum (fun n' : ℤ => AddCircle.fourierCoeff F ((n - n') * m) * y n')
      (AddCircle.fourierCoeff (fun t => F t * lift (T := T) hm y hy t) (n * m)) := by
  have H := hasSum_fourierCoeff_mul_of_bounded F hF C hC (lift hm y hy) (n * m)
  rw [← (int_mul_natCast_injective hm).hasSum_iff (fun j hj => by simp [lift_coeff, spread_off m y j hj])] at H
  convert H using 1
  funext n'
  simp only [Function.comp_apply, lift_coeff_mul]
  congr 2
  ring

theorem outer_hasSum {m : ℕ} (hm : 1 ≤ m) (x : ℤ → ℂ) (hx : Summable (fun n => ‖x n‖ ^ 2))
    (Z : AddCircle T → ℂ) (hZ : MemLp Z 2 AddCircle.haarAddCircle) :
    HasSum (fun n : ℤ => conj (x n) * AddCircle.fourierCoeff Z (n * m))
      (∫ t, conj (lift (T := T) hm x hx t) * Z t ∂AddCircle.haarAddCircle) := by
  have H := hasSum_conj_mul_fourierCoeff (lift hm x hx) Z hZ
  rw [← (int_mul_natCast_injective hm).hasSum_iff (fun j hj => by simp [lift_coeff, spread_off m x j hj])] at H
  convert H using 1
  funext n
  simp only [Function.comp_apply, lift_coeff_mul]

def bandPairing {m : ℕ} (F : Fin 3 → Fin 3 → AddCircle T → ℂ) (ω : ℤ → Fin 3 → ℂ) (n n' : ℤ) : ℂ :=
  ∑ a, conj (ω n a) * ∑ b, AddCircle.fourierCoeff (F a b) ((n - n') * m) * ω n' b

theorem bandPairing_bound {m : ℕ} (hm : 1 ≤ m) (F : Fin 3 → Fin 3 → AddCircle T → ℂ)
    (hFm : ∀ a b, AEStronglyMeasurable (F a b) AddCircle.haarAddCircle) (C : ℝ) (hC : ∀ a b t, ‖F a b t‖ ≤ C)
    (hreal : ∀ a b t, (F a b t).im = 0) (lam : ℝ)
    (hle : ∀ t (u : Fin 3 → ℝ), ∑ a, ∑ b, u a * (F a b t).re * u b ≤ lam * ∑ a, u a ^ 2)
    (ω : ℤ → Fin 3 → ℂ) (hω : ∀ a, Summable (fun n => ‖ω n a‖ ^ 2)) :
    (∀ n, Summable (fun n' => bandPairing (m := m) F ω n n')) ∧ Summable (fun n => ∑' n', bandPairing (m := m) F ω n n') ∧
      (∑' n, ∑' n', bandPairing (m := m) F ω n n').re ≤ lam * ∑' n, ∑ a, ‖ω n a‖ ^ 2 := by
  set X : Fin 3 → Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) := fun a => lift hm (fun n => ω n a) (hω a) with hX
  have hZ : ∀ a b, MemLp (fun t => F a b t * X b t) 2 AddCircle.haarAddCircle :=
    fun a b => memLp_two_bounded_mul_haarAddCircle (F a b) (hFm a b) C (hC a b) (X b)
  have hin : ∀ n, HasSum (fun n' => bandPairing (m := m) F ω n n')
      (∑ a, conj (ω n a) * ∑ b, AddCircle.fourierCoeff (fun t => F a b t * X b t) (n * m)) := by
    intro n
    refine hasSum_sum fun a _ => ?_
    refine HasSum.mul_left _ ?_
    exact hasSum_sum fun b _ => inner_hasSum hm (F a b) (hFm a b) C (hC a b) (fun n => ω n b) (hω b) n
  have hout : HasSum (fun n => ∑ a, conj (ω n a) * ∑ b, AddCircle.fourierCoeff (fun t => F a b t * X b t) (n * m))
      (∑ a, ∑ b, ∫ t, conj (X a t) * (F a b t * X b t) ∂AddCircle.haarAddCircle) := by
    refine hasSum_sum fun a _ => ?_
    simp_rw [Finset.mul_sum]
    exact hasSum_sum fun b _ => outer_hasSum hm (fun n => ω n a) (hω a) _ (hZ a b)
  have htsum : ∀ n, ∑' n', bandPairing (m := m) F ω n n'
      = ∑ a, conj (ω n a) * ∑ b, AddCircle.fourierCoeff (fun t => F a b t * X b t) (n * m) := fun n => (hin n).tsum_eq
  refine ⟨fun n => (hin n).summable, ?_, ?_⟩
  · simp_rw [htsum]; exact hout.summable
  · simp_rw [htsum]
    rw [hout.tsum_eq]
    have hint : ∀ a b, Integrable (fun t => conj (X a t) * (F a b t * X b t)) AddCircle.haarAddCircle := by
      intro a b
      refine (MeasureTheory.L2.integrable_inner (X a) (hZ a b).toLp).congr ?_
      filter_upwards [(hZ a b).coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply]
      ring
    have hsq : ∀ a, Integrable (fun t => ‖X a t‖ ^ 2) AddCircle.haarAddCircle :=
      fun a => (memLp_two_iff_integrable_sq_norm (Lp.memLp (X a)).aestronglyMeasurable).1 (Lp.memLp (X a))
    have e1 : (∑ a, ∑ b, ∫ t, conj (X a t) * (F a b t * X b t) ∂AddCircle.haarAddCircle)
        = ∫ t, ∑ a, ∑ b, conj (X a t) * (F a b t * X b t) ∂AddCircle.haarAddCircle := by
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => hint a b]
    have hint2 : Integrable (fun t => ∑ a, ∑ b, conj (X a t) * (F a b t * X b t)) AddCircle.haarAddCircle :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b
    have hre := integral_re hint2
    simp only [RCLike.re_to_complex] at hre
    rw [e1, ← hre]
    have e2 : lam * ∑' n, ∑ a, ‖ω n a‖ ^ 2 = ∫ t, lam * ∑ a, ‖X a t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      rw [integral_const_mul, integral_finsetSum _ fun a _ => hsq a, Summable.tsum_finsetSum fun a _ => hω a]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hX, lift_sq]
    rw [e2]
    refine integral_mono hint2.re ((integrable_finsetSum _ fun a _ => hsq a).const_mul lam) fun t => ?_
    exact re_sum_conj_mul_mul_le (fun a b => F a b t) (fun a b => hreal a b t) lam (hle t) (fun a => X a t)

theorem frame_quad (θ : ℝ) (M : Space →L[ℝ] Space) (u : Fin 3 → ℝ) :
    ∑ a, ∑ b, u a * frameMat θ M a b * u b
      = inner ℝ (M (∑ b, u b • frameUnit θ b)) (∑ a, u a • frameUnit θ a) := by
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp only [Fin.sum_univ_three, frameMat, frameUnit, RCLike.conj_to_real]
  ring

theorem frame_sq (θ : ℝ) (u : Fin 3 → ℝ) : ‖∑ a, u a • frameUnit θ a‖ ^ 2 = ∑ a, u a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, frame_orth, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Finset.mem_univ, sq]

attribute [local instance] fact_zero_lt_pi_sub_neg_pi

theorem mode_coeff (m : ℕ) (β : ℤ) (G : Space → (Space →L[ℝ] Space)) (a b : Fin 3) (p : ℝ × ℝ) :
    modeMat m β G p.1 p.2 a b = AddCircle.fourierCoeff (AddCircle.liftIoc (π - -π) (-π)
      (fun θ => (frameMat θ (G (cylPoint p.1 θ p.2)) a b : ℂ))) (β * m) := by
  have hab : -π < π := by linarith [Real.pi_pos]
  have hT2 : π - -π = 2 * π := by ring
  have e0 : AddCircle.fourierCoeff (T := π - -π) (AddCircle.liftIoc (π - -π) (-π)
      (fun θ => (frameMat θ (G (cylPoint p.1 θ p.2)) a b : ℂ))) (β * m)
      = AddCircle.fourierCoeffOn hab (fun θ => (frameMat θ (G (cylPoint p.1 θ p.2)) a b : ℂ)) (β * m) := rfl
  rw [e0, fourierCoeffOn_eq_integral _ _ hab]
  set g : ℝ → ℂ := fun θ => AddCircle.fourier (-(β * (m : ℤ))) (θ : AddCircle (π - -π)) •
    (frameMat θ (G (cylPoint p.1 θ p.2)) a b : ℂ) with hg
  have hper : Function.Periodic g (π - -π) := by
    intro θ
    simp only [hg, AddCircle.coe_add_period]
    congr 2
    rw [hT2]
    simp only [frameMat, cylPoint, radialUnit, angularUnit, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + (π - -π) = π by ring, hT2] at hshift
  unfold modeMat
  rw [← hshift, Complex.real_smul]
  congr 1
  · push_cast; ring
  · refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hg, smul_eq_mul]
    rw [fourier_coe_apply]
    congr 2
    simp only [azimuth]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring

end Breakdown.CellCert.CellAnalysis.CircleProduct
