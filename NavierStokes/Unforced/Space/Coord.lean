/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs

/-!
# Coordinates of `ℝ³`: unit vectors, norms, inner products and linear maps

Coordinate facts about `ℝ³` and its unit vectors `unitVector j` that the package needs again and
again are proved here once, for example `|y m| ≤ ‖y‖` and that a continuous linear map is determined
by its values on the three unit vectors. The two lemmas used most are `Breakdown.norm_unitVector`,
`‖unitVector j‖ = 1`, and `Breakdown.vec_expand`, `u = ∑ j, u j • unitVector j`. More than 400
modules use these lemmas, among them `NavierStokes.Unforced.Cert.CoerciveSmoothBase`.

## Motivation

Which coordinate facts about `Breakdown.Space = ℝ³` and its basis `Breakdown.unitVector` do the
modules of the library use again and again? This module proves each of them once, so that no module
proves it again (question `unforced`: the facts serve every chain of the library).

## The idea

A vector is the sum of its coordinates times the unit vectors; its norm squared is the sum of the
squares of its coordinates; each coordinate is at most the norm in absolute value; the inner product
is the sum of the products of the coordinates, and a coordinate is the inner product with a unit
vector. A continuous linear map of `ℝ³` is determined by its values on the three unit vectors, and
its norm is at most the sum of their norms. Coordinates of a continuous field are continuous and
coordinates of a field of compact support have compact support. The module also has the first
algebraic facts on the operators of `Defs.lean`: the divergence of a constant field and of the
identity, the bound of `gradientAt` by the derivative, and the fact that weak gradients
(`IsWeakGradient`) add, subtract and scale. The proofs unfold `unitVector` to
`EuclideanSpace.single` and call `simp`, `fun_prop` or the lemma of Mathlib for `EuclideanSpace`.

## Main results

* **general lemma** `Breakdown.norm_unitVector`: each standard basis vector `unitVector j` of `ℝ³`
  has norm one (used in 69 modules).
* **general lemma** `Breakdown.vec_expand`: every `u` in `ℝ³` is the sum of its coordinates times
  the unit vectors: `u = ∑ j, u j • unitVector j` (used in 47 modules).
* **general lemma** `Breakdown.coord_abs_le`: for every `y` in `ℝ³` and every index `m`,
  `|y m| ≤ ‖y‖` (used in 39 modules).
* **general lemma** `Breakdown.continuous_coord`: for every index `i`, the coordinate function
  `y ↦ y i` on `ℝ³` is continuous (used in 26 modules).
* **general lemma** `Breakdown.memLp_col2`: let `H` be an almost everywhere strongly measurable map
  from `ℝ³` to the continuous bilinear maps on `ℝ³` with values in `ℝ³`, with
  `y ↦ ∑ i, ∑ j, ‖H y (unitVector i) (unitVector j)‖ ^ 2` integrable. Then for all `i`, `j` the
  entry `y ↦ H y (unitVector i) (unitVector j)` is in `L²` (used in 20 modules).
* **general lemma** `Breakdown.inner_unit`: for every `x` in `ℝ³` and every index `i`, the inner
  product of `x` with `unitVector i` is the coordinate `x i` (used in 19 modules).
* **general lemma** `Breakdown.norm_sq_three`: for every `y` in `ℝ³`,
  `‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2` (used in 18 modules).

There are 102 further lemmas of the same kind. Each has its own docstring.

* **definition** `Breakdown.scaledField`, `Breakdown.tensorField`, `Breakdown.SlopeBoundOn`,
  `Breakdown.ballPart`, `Breakdown.dampedField` and 1 more; **general lemma**
  `Breakdown.SlopeBoundOn.congr`, `Breakdown.sum_coord_apply`, `Breakdown.SlopeBoundOn.mono`,
  `Breakdown.norm_dampedField_sq`, `Breakdown.SlopeBoundOn.add` and 4 more, in the last section of
  the file: definitions and basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Defs`. 411 modules of the library use at least one of its
lemmas; those that use the most are `NavierStokes.Unforced.Cert.CoerciveSmoothBase`,
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityTransport` and
`NavierStokes.Unforced.CertCell.AssemblyRemainderAnnihilates`.

## What stays open

Nothing is left unproved. The statements are about `ℝ³` only, because the package fixes
`Breakdown.Space`; most hold in every dimension with the same proof, and some are in Mathlib or
PDEAtlas in that generality under other names.
-/

@[expose] public section

noncomputable section

namespace Breakdown

open Filter in
open scoped ContDiff Topology in
/-- For every nonzero `z` in `ℝ³`, the linear functional `‖z‖⁻¹ • innerSL ℝ z`, which sends `v` to
`‖z‖⁻¹ * inner ℝ z v`, has norm one. -/
theorem normMap_norm {z : Space} (hz : z ≠ 0) : ‖‖z‖⁻¹ • innerSL ℝ z‖ = 1 := by
  rw [norm_smul, innerSL_apply_norm, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

open MeasureTheory in
/-- For every `y` in `ℝ³`, the third coordinate satisfies `|y 2| ≤ ‖y‖`. -/
theorem coord_two_le (y : Space) : |y 2| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y 2
  simpa [Real.norm_eq_abs] using this

section

open MeasureTheory
open scoped ContDiff

/-- If `H : ℝ³ → (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³)` is almost everywhere strongly measurable for Lebesgue
measure, then so is `y ↦ H y (unitVector j) (unitVector i)` for all indices `j`, `i`. -/
theorem meas_H {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hH : AEStronglyMeasurable H volume) (j i : Fin 3) :
    AEStronglyMeasurable (fun y => H y (unitVector j) (unitVector i)) volume :=
  (ContinuousLinearMap.apply ℝ Space (unitVector i)).continuous.comp_aestronglyMeasurable
    ((ContinuousLinearMap.apply ℝ (Space →L[ℝ] Space) (unitVector j)).continuous.comp_aestronglyMeasurable hH)

/-- For every `c : Fin 3 → ℝ` and every index `i`, the coordinate `i` of `∑ j, c j • unitVector j`
is `c i`. -/
theorem sum_unit_apply (c : Fin 3 → ℝ) (i : Fin 3) : (∑ j : Fin 3, c j • unitVector j) i = c i := by
  fin_cases i <;> simp [unitVector, Fin.sum_univ_three]

/-- For every index `i` and every `u` in `ℝ³`, the inner product of `unitVector i` with `u` is the
coordinate `u i`. -/
theorem unit_inner (i : Fin 3) (u : Space) : inner ℝ (unitVector i) u = u i := by
  simp [unitVector, EuclideanSpace.inner_single_left]

/-- For every `y` in `ℝ³` and every index `j`, `|y j| / ‖y‖ ≤ 1`. At `y = 0` the quotient is zero,
and otherwise `|y j| ≤ ‖y‖`. -/
theorem coord_div_le_one (y : Space) (j : Fin 3) : |y j| / ‖y‖ ≤ 1 := by
  rcases eq_or_ne y 0 with h | h
  · simp [h]
  · rw [div_le_one (norm_pos_iff.2 h)]
    have := PiLp.norm_apply_le y j
    rwa [Real.norm_eq_abs] at this

/-- Let `g` map `ℝ³` to a finite-dimensional real normed space. If for every real `R` the map `g` is
Lipschitz on the closed ball of radius `R` about `0`, then `g` is differentiable at almost
every point of `ℝ³`. By Rademacher's theorem on each ball of integer radius. -/
theorem ae_differentiableAt_of_slopeOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : Breakdown.Space → F}
    (hg : ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L g (Metric.closedBall 0 R)) :
    ∀ᵐ y ∂(volume : Measure Breakdown.Space), DifferentiableAt ℝ g y := by
  have hn : ∀ n : ℕ, ∀ᵐ y ∂(volume : Measure Breakdown.Space), y ∈ Metric.ball (0 : Breakdown.Space) n → DifferentiableAt ℝ g y := by
    intro n
    obtain ⟨L, hL⟩ := hg n
    have hLb : LipschitzOnWith L g (Metric.ball 0 n) := hL.mono Metric.ball_subset_closedBall
    filter_upwards [hLb.ae_differentiableWithinAt_of_mem (μ := volume)] with y hy hyb
    exact (hy hyb).differentiableAt (Metric.isOpen_ball.mem_nhds hyb)
  filter_upwards [ae_all_iff.2 hn] with y hy
  obtain ⟨n, hn'⟩ := exists_nat_gt ‖y‖
  exact hy n (mem_ball_zero_iff.2 hn')

end

open MeasureTheory in
open scoped ContDiff Convolution Pointwise in
/-- Every `u` in `ℝ³` is the sum of its coordinates times the unit vectors:
`u = ∑ j, u j • unitVector j`. -/
theorem vec_expand (u : Space) : u = ∑ j : Fin 3, u j • unitVector j := by
  ext i; fin_cases i <;> simp [unitVector, Fin.sum_univ_three]

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- For all `a`, `b` in `ℝ³`, `‖a - b‖ ^ 6 ≤ 64 * (‖a‖ ^ 6 + ‖b‖ ^ 6)`. By the triangle inequality
`‖a - b‖` is at most twice the larger of `‖a‖` and `‖b‖`, and `2 ^ 6 = 64`. -/
theorem sixth_sub_le (a b : Space) : ‖a - b‖ ^ 6 ≤ 64 * (‖a‖ ^ 6 + ‖b‖ ^ 6) := by
  have h := norm_sub_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have h1 : ‖a - b‖ ^ 6 ≤ (‖a‖ + ‖b‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) h 6
  rcases le_total ‖a‖ ‖b‖ with hab | hab
  · have h2 : (‖a‖ + ‖b‖) ^ 6 ≤ (2 * ‖b‖) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h3 : 0 ≤ ‖a‖ ^ 6 := by positivity
    nlinarith
  · have h2 : (‖a‖ + ‖b‖) ^ 6 ≤ (2 * ‖a‖) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h3 : 0 ≤ ‖b‖ ^ 6 := by positivity
    nlinarith

/-- For every `a` in `ℝ³` and every index `i`, the coordinate projection `EuclideanSpace.proj i`, a
continuous linear map from `ℝ³` to `ℝ`, sends `a` to its coordinate `a i`. -/
theorem proj_apply (a : Space) (i : Fin 3) : (EuclideanSpace.proj i : Space →L[ℝ] ℝ) a = a i := rfl

/-- For every `x` in `ℝ³` and every index `i`, the inner product of `unitVector i` with `x` is the
coordinate `x i`. -/
theorem unit_inner' (x : Space) (i : Fin 3) : inner ℝ (unitVector i) x = x i := unit_inner i x

/-- Every `v` in `ℝ³` is `v 0 • unitVector 0 + v 1 • unitVector 1 + v 2 • unitVector 2`. -/
theorem vec_eq (v : Space) : v = v 0 • unitVector 0 + v 1 • unitVector 1 + v 2 • unitVector 2 := by
  ext i
  fin_cases i <;> simp [unitVector]

/-- For a continuous linear map `L : ℝ³ → ℝ³` and every `u`, `L u = ∑ k, u k • L (unitVector k)`. -/
theorem clm_expand (L : Space →L[ℝ] Space) (u : Space) : L u = ∑ k : Fin 3, u k • L (unitVector k) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
  simp [unitVector, map_sum, map_smul]

/-- For every `p : ℝ³ → ℝ` and every `y`, `‖gradientAt p y‖ ≤ 3 * ‖fderiv ℝ p y‖`. Each of the
three terms of the gradient has norm at most `‖fderiv ℝ p y‖`. -/
theorem norm_gradientAt_le (p : Space → ℝ) (y : Space) : ‖gradientAt p y‖ ≤ 3 * ‖fderiv ℝ p y‖ := by
  unfold gradientAt
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i : Fin 3, ‖fderiv ℝ p y (Breakdown.unitVector i) • Breakdown.unitVector i‖ ≤ ‖fderiv ℝ p y‖ := by
    intro i
    have hu : ‖Breakdown.unitVector i‖ = 1 := by simp [Breakdown.unitVector]
    rw [norm_smul, hu, mul_one]
    simpa [hu] using (fderiv ℝ p y).le_opNorm (Breakdown.unitVector i)
  calc ∑ i : Fin 3, ‖fderiv ℝ p y (Breakdown.unitVector i) • Breakdown.unitVector i‖ ≤ ∑ _i : Fin 3, ‖fderiv ℝ p y‖ :=
        Finset.sum_le_sum fun i _ => h i
    _ = 3 * ‖fderiv ℝ p y‖ := by simp

/-- Let `f : ℝ³ → G` with `G` a real normed space. If `f x = 0` for every `x` with `R < ‖x‖`, then
`fderiv ℝ f y = 0` for every `y` with `R < ‖y‖`. The set where `R < ‖x‖` is open, so `f` is
zero near `y`. -/
theorem fderiv_eq_zero_far {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Space → G} {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → f x = 0) {y : Space} (hy : R < ‖y‖) : fderiv ℝ f y = 0 := by
  have h : f =ᶠ[nhds y] fun _ => 0 :=
    Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hy) fun x hx => hf x hx
  rw [h.fderiv_eq]
  exact fderiv_const_apply 0

/-- For a continuous linear map `L : ℝ³ → ℝ³` and every `x`,
`‖L x‖ ≤ ‖x‖ * ∑ i, ‖L (unitVector i)‖`. The vector `x` is expanded in the unit vectors, and
`|x i| ≤ ‖x‖`. -/
theorem norm_apply_le_sum (L : Space →L[ℝ] Space) (x : Space) :
    ‖L x‖ ≤ ‖x‖ * ∑ i : Fin 3, ‖L (Breakdown.unitVector i)‖ := by
  have hx : x = ∑ i : Fin 3, x i • Breakdown.unitVector i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
    simp [Breakdown.unitVector, EuclideanSpace.basisFun_apply]
  rw [hx, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul]
  gcongr
  rw [← hx]
  exact PiLp.norm_apply_le x i

/-- Let `W : ℝ → ℝ³ → ℝ³` and a real `D` satisfy
`‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)` for all `σ`, all `y` and all `j ≤ 2`.
Then `0 ≤ D`. The bound at `σ = 0`, `y = 0`, `j = 0` has a nonnegative left side and the right
side `D`. -/
theorem decay_const_nonneg (W : ℝ → Space → Space) {D : ℝ} (hD : ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)) : 0 ≤ D := by
  have := hD 0 0 0 (by norm_num)
  have h := le_trans (norm_nonneg _) this
  simpa using h

/-- For every `r : Fin 3 → ℝ`, `‖∑ i, r i • unitVector i‖ ^ 2 = ∑ i, r i ^ 2`. -/
theorem norm_coordVec (r : Fin 3 → ℝ) : ‖∑ i : Fin 3, r i • unitVector i‖ ^ 2 = ∑ i : Fin 3, r i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [unitVector, Fin.sum_univ_three]

/-- For every `f : ℝ³ → ℝ³` and every `y`, the norm of the second iterated derivative
`iteratedFDeriv ℝ 2 f y` equals the norm of `fderiv ℝ (fun x => fderiv ℝ f x) y`, the
derivative of the derivative. -/
theorem norm_secondDeriv_eq (f : Space → Space) (y : Space) :
    ‖iteratedFDeriv ℝ 2 f y‖ = ‖fderiv ℝ (fun x => fderiv ℝ f x) y‖ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

/-- If `g₁` is a weak gradient of `f₁` and `g₂` is a weak gradient of `f₂` (`IsWeakGradient`), then
`y ↦ g₁ y - g₂ y` is a weak gradient of `y ↦ f₁ y - f₂ y`. Local integrability passes to
differences, and the integrals split because each term is integrable against a test function. -/
theorem weak_sub {f₁ f₂ : Breakdown.Space → Breakdown.Space} {g₁ g₂ : Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space)}
    (h₁ : IsWeakGradient f₁ g₁) (h₂ : IsWeakGradient f₂ g₂) :
    IsWeakGradient (fun y => f₁ y - f₂ y) (fun y => g₁ y - g₂ y) := by
  refine ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, fun φ hφ i => ?_⟩
  have hI : ∀ {g : Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space)}, LocallyIntegrable g volume →
      Integrable (fun y => φ y • g y (unitVector i)) volume := fun hg =>
    (hg.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2).apply_continuousLinearMap
      (unitVector i)
  have hJ : ∀ {f : Breakdown.Space → Breakdown.Space}, LocallyIntegrable f volume →
      Integrable (fun y => fderiv ℝ φ y (unitVector i) • f y) volume := fun hf =>
    hf.integrable_smul_left_of_hasCompactSupport
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const) (hφ.2.fderiv_apply (𝕜 := ℝ) _)
  have e1 : (fun y => φ y • (g₁ y - g₂ y) (unitVector i)) =
      fun y => φ y • g₁ y (unitVector i) - φ y • g₂ y (unitVector i) := by
    funext y
    rw [sub_apply, smul_sub]
  have e2 : (fun y => fderiv ℝ φ y (unitVector i) • (f₁ y - f₂ y)) =
      fun y => fderiv ℝ φ y (unitVector i) • f₁ y - fderiv ℝ φ y (unitVector i) • f₂ y := by
    funext y
    rw [smul_sub]
  show ∫ y, φ y • (g₁ y - g₂ y) (unitVector i) = -∫ y, fderiv ℝ φ y (unitVector i) • (f₁ y - f₂ y)
  rw [e1, e2, integral_sub (hI h₁.2.1) (hI h₂.2.1), integral_sub (hJ h₁.1) (hJ h₂.1), h₁.2.2 φ hφ i,
    h₂.2.2 φ hφ i]
  abel

/-- For a finite set `s` of indices, vectors `v l` of `ℝ³` and a coordinate `c`, the coordinate `c`
of the sum `∑ l ∈ s, v l` is the sum `∑ l ∈ s, v l c` of the coordinates. -/
theorem sum_component {ι : Type*} (s : Finset ι) (v : ι → Space) (c : Fin 3) :
    (∑ l ∈ s, v l) c = ∑ l ∈ s, v l c := by
  simp

/-- For a continuous linear map `L` from `ℝ³` to a real normed space and every `u` in `ℝ³`,
`L u = ∑ j, u j • L (unitVector j)`. By linearity, after expanding `u` in the standard basis. -/
theorem clm_apply_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Space →L[ℝ] E)
    (u : Space) : L u = ∑ j : Fin 3, u j • L (unitVector j) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, unitVector]

/-- For every `x` in `ℝ³` and every index `i`, the inner product of `x` with `unitVector i` is the
coordinate `x i`. -/
theorem inner_unit (x : Space) (i : Fin 3) : inner ℝ x (unitVector i) = x i := by
  simp [unitVector, EuclideanSpace.inner_single_right]

/-- A continuous linear map `L : ℝ³ → ℝ³` with `L (unitVector j) = 0` for every `j` is zero. Every
vector is a combination of the three unit vectors. -/
theorem clm_eq_zero {L : Space →L[ℝ] Space} (h : ∀ j, L (unitVector j) = 0) : L = 0 := by
  have h' : ∀ j, L (EuclideanSpace.single j 1) = 0 := h
  ext1 x
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, h']

/-- Two vectors `a`, `b` of `ℝ³` with `inner ℝ (unitVector i) a = inner ℝ (unitVector i) b` for
every index `i` are equal. The inner product with `unitVector i` is the coordinate `i`. -/
theorem vec_ext {a b : Space} (h : ∀ i : Fin 3, inner ℝ (unitVector i) a = inner ℝ (unitVector i) b) :
    a = b := by
  ext i
  have := h i
  simpa [unitVector, EuclideanSpace.inner_single_left] using this

/-- For every `x` in `ℝ³` and every index `c`, the coordinate `x c` is the inner product
`⟪unitVector c, x⟫`. -/
theorem coord_inner (x : Space) (c : Fin 3) : x c = inner ℝ (unitVector c) x :=
  Eq.symm (unit_inner c x)

end

open MeasureTheory in
open scoped ContDiff ENNReal Topology in
/-- For every `v` in `ℝ³`, the complex number with real part `v 0` and imaginary part `v 1` has
norm at most `‖v‖`. The square of this norm is `v 0 ^ 2 + v 1 ^ 2`, which is at most
`‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2`. -/
theorem plane_le (v : Space) : ‖(⟨v 0, v 1⟩ : ℂ)‖ ≤ ‖v‖ := by
  have h1 : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have h2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0) |>.1
    (by rw [h1, h2]; nlinarith [sq_nonneg (v 2)])

open MeasureTheory in
open scoped ContDiff RealInnerProductSpace Topology in
/-- For all indices `i`, `j`, the coordinate `j` of `unitVector i` is `1` if `j = i` and `0`
otherwise. -/
theorem unitVector_apply (i j : Fin 3) : unitVector i j = if j = i then 1 else 0 := by
  simp [unitVector]

section

open MeasureTheory
open scoped ENNReal

/-- For all `x`, `y` in `ℝ³`, `‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2`. -/
theorem norm_add_sq_le (x y : Space) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [norm_add_sq_real x y, norm_sub_sq_real x y, sq_nonneg ‖x - y‖]

/-- For all `x`, `y` in `ℝ³`, `‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2`. -/
theorem sq_norm_sub_le (x y : Space) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [norm_add_sq_real x y, norm_sub_sq_real x y, sq_nonneg ‖x + y‖]

end

open MeasureTheory Filter in
open scoped ContDiff ENNReal in
/-- Let `f : ℝ³ → F` with `F` a real normed space. At every `y`, the norm of the second iterated
derivative `iteratedFDeriv ℝ 2 f y` equals the norm of `fderiv ℝ (fun x => fderiv ℝ f x) y`,
the derivative of the derivative. -/
theorem norm_iter_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space → F) (y : Space) :
    ‖iteratedFDeriv ℝ 2 f y‖ = ‖fderiv ℝ (fun x => fderiv ℝ f x) y‖ := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := y) (n := 1)
  rw [norm_iteratedFDeriv_one] at h
  exact h.symm

section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

/-- If `φ` is a divergence-free test field on space-time (`IsSpaceTimeTestField`), then
`(s, y) ↦ φ s y` is continuous on `ℝ × ℝ³`. -/
theorem continuous_test {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    Continuous (fun z : ℝ × Space => φ z.1 z.2) := hφ.1.continuous

/-- Let `K ≥ 0`, `q` real, `y` in `ℝ³` and `L : ℝ³ → ℝ³` continuous and linear. If
`‖L‖ ≤ K / (1 + ‖y‖) ^ (q + 1)`, then `‖L y‖ ≤ K / (1 + ‖y‖) ^ q`. This follows from
`‖L y‖ ≤ ‖L‖ * ‖y‖` and `‖y‖ ≤ 1 + ‖y‖`. -/
theorem apply_self_le {K q : ℝ} (hK : 0 ≤ K) {L : Space →L[ℝ] Space} (y : Space)
    (hL : ‖L‖ ≤ K / (1 + ‖y‖) ^ (q + 1)) : ‖L y‖ ≤ K / (1 + ‖y‖) ^ q := by
  have ht0 : 0 < 1 + ‖y‖ := by positivity
  have h1 : ‖y‖ ≤ 1 + ‖y‖ := by linarith
  calc ‖L y‖ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
    _ ≤ K / (1 + ‖y‖) ^ (q + 1) * (1 + ‖y‖) := mul_le_mul hL h1 (norm_nonneg _) (by positivity)
    _ = K / (1 + ‖y‖) ^ q := by
        rw [Real.rpow_add_one ht0.ne']
        have := Real.rpow_pos_of_pos ht0 q
        field_simp

/-- For every `R > 0` and every `y` in `ℝ³`, `‖R⁻¹ • y‖ = R⁻¹ * ‖y‖`. -/
theorem norm_inv_smul {R : ℝ} (hR : 0 < R) (y : Space) : ‖R⁻¹ • y‖ = R⁻¹ * ‖y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]

end

open MeasureTheory Filter in
open scoped ENNReal in
/-- Let `Y` be a real normed space. The operator norm of a continuous linear map `L : ℝ³ → Y` is at
most `∑ i, ‖L (unitVector i)‖`. Each `x` is expanded in the unit vectors, and `|x i| ≤ ‖x‖`. -/
theorem opNorm_le_sum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : Space →L[ℝ] Y) :
    ‖L‖ ≤ ∑ i : Fin 3, ‖L (Breakdown.unitVector i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ i : Fin 3, x i • Breakdown.unitVector i := by
    ext j
    fin_cases j <;> simp [Breakdown.unitVector, Fin.sum_univ_three]
  calc ‖L x‖ = ‖∑ i : Fin 3, x i • L (Breakdown.unitVector i)‖ := by
        conv_lhs => rw [hx]
        rw [map_sum]
        simp only [map_smul]
    _ ≤ ∑ i : Fin 3, ‖x i • L (Breakdown.unitVector i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ‖L (Breakdown.unitVector i)‖ * ‖x‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)
    _ = (∑ i : Fin 3, ‖L (Breakdown.unitVector i)‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm

section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- Let `F : ℝ → ℝ³ → ℝ³`, `ψ : ℝ × ℝ³ → ℝ³` and a natural number `M` be such that every `z` with
`ψ z ≠ 0` lies in the box `B = [-M, M] × ℝ³`. Then at every `z = (s, y)`,
`‖⟪F s y, ψ z⟫‖ ≤ 1_B(z) * ‖F s y‖ ^ 2 + ‖ψ z‖ ^ 2`, with `1_B` the indicator of `B`. By
Cauchy-Schwarz and `a * b ≤ a ^ 2 + b ^ 2` when `ψ z ≠ 0`, and the left side is zero otherwise. -/
theorem pairing_bound_box {F : ℝ → Space → Space} {ψ : ℝ × Space → Space} {M : ℕ}
    (hM : ∀ z : ℝ × Space, ψ z ≠ 0 → z ∈ Icc (-(M : ℝ)) M ×ˢ (univ : Set Space)) (z : ℝ × Space) :
    ‖inner ℝ (F z.1 z.2) (ψ z)‖ ≤
      (Icc (-(M : ℝ)) M ×ˢ (univ : Set Space)).indicator (fun z : ℝ × Space => ‖F z.1 z.2‖ ^ 2) z
        + ‖ψ z‖ ^ 2 := by
  by_cases hz : ψ z = 0
  · rw [hz, inner_zero_right, norm_zero]
    exact add_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _) (sq_nonneg _)
  · rw [indicator_of_mem (hM z hz), Real.norm_eq_abs]
    have h := abs_real_inner_le_norm (F z.1 z.2) (ψ z)
    have h2 : 0 ≤ (‖F z.1 z.2‖ - ‖ψ z‖) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (F z.1 z.2), norm_nonneg (ψ z)]

/-- If `ψ : ℝ × ℝ³ → ℝ³` has compact support, then there is a natural number `M` such that every
`z` with `ψ z ≠ 0` lies in `[-M, M] × ℝ³`. The support is bounded, and `|z.1| ≤ ‖z‖`. -/
theorem support_subset_box {ψ : ℝ × Space → Space} (hc : HasCompactSupport ψ) :
    ∃ M : ℕ, ∀ z : ℝ × Space, ψ z ≠ 0 → z ∈ Icc (-(M : ℝ)) M ×ˢ (univ : Set Space) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hc.isCompact.isBounded
  obtain ⟨M, hM⟩ := exists_nat_gt R
  refine ⟨M, fun z hz => ?_⟩
  have h1 : ‖z‖ ≤ R := hR z (subset_tsupport _ hz)
  have h2 : |z.1| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le z
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  · linarith [neg_abs_le z.1]
  · linarith [le_abs_self z.1]

/-- If `φ : ℝ³ → ℝ³` has compact support, then for every index `i` the coordinate `y ↦ φ y i` has
compact support. -/
theorem coord_hasCompactSupport {φ : Space → Space} (hc : HasCompactSupport φ) (i : Fin 3) :
    HasCompactSupport (fun y => φ y i) :=
  hc.comp_left (g := fun w : Space => w i) (by simp)

/-- For every `y` in `ℝ³` and every natural number `r`, the real power `(1 + ‖y‖) ^ (-(r : ℝ))` is
the inverse of the natural power `(1 + ‖y‖) ^ r`. -/
theorem inv_weight (y : Space) (r : ℕ) : (1 + ‖y‖) ^ (-(r : ℝ)) = ((1 + ‖y‖) ^ r)⁻¹ := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- For every `s > 0` and every `y` in `ℝ³`, `‖s • y‖ = s * ‖y‖`. -/
theorem norm_smul_pos {s : ℝ} (hs : 0 < s) (y : Space) : ‖s • y‖ = s * ‖y‖ := by
  rw [norm_smul, Real.norm_of_nonneg hs.le]

end

section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- For a continuous linear functional `L : ℝ³ → ℝ` and every `u` in `ℝ³`,
`L u = ∑ k, u k * L (unitVector k)`. -/
theorem lin_expand (L : Space →L[ℝ] ℝ) (u : Space) :
    L u = ∑ k : Fin 3, u k * L (unitVector k) := clm_apply_eq_sum L u

/-- Each standard basis vector `unitVector j` of `ℝ³` has norm one. -/
theorem norm_unitVector (j : Fin 3) : ‖unitVector j‖ = 1 := by simp [unitVector]

end

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal Convolution in
/-- For all `x`, `y` in `ℝ³`, the inner product is `⟪x, y⟫ = ∑ c, x c * y c`. -/
theorem inner_eq_sum (x y : Space) : inner ℝ x y = ∑ c, x c * y c := by
  simp [PiLp.inner_apply, mul_comm]

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal NNReal Convolution in
/-- Let `G : ℝ³ → (ℝ³ →L[ℝ] ℝ³)` and `H : ℝ³ → (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³)`. If for every `j` the map
`y ↦ (H y).flip (unitVector j)` is a weak gradient of `y ↦ G y (unitVector j)`
(`IsWeakGradient`), then for every `i` the function `y ↦ H y (unitVector i) (unitVector i)` is
locally integrable. It is the value at `unitVector i` of a locally integrable weak gradient. -/
theorem diag_locallyIntegrable {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hH : ∀ j : Fin 3, IsWeakGradient (fun y => G y (unitVector j)) (fun y => (H y).flip (unitVector j)))
    (i : Fin 3) : LocallyIntegrable (fun y => H y (unitVector i) (unitVector i)) volume := fun x => by
  have h := (ContinuousLinearMap.apply ℝ Space (unitVector i)).integrableAtFilter_comp ((hH i).2.1 x)
  simpa [Function.comp_def] using h

section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

/-- Let `f : ℝ³ → E` with `E` a normed abelian group. If `f y = 0` for every `y` with `R < ‖y‖`,
then `f` has compact support. The function vanishes outside the closed ball of radius `R` about
the origin, which is compact. -/
theorem compact_of_zero {E : Type*} [NormedAddCommGroup E] {f : Space → E} {R : ℝ}
    (h : ∀ y, R < ‖y‖ → f y = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) fun y hy =>
    h y (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy)

/-- If `g` is a weak gradient of the field `f` on `ℝ³` (`IsWeakGradient f g`), then for every real
`a` the map `y ↦ a • g y` is a weak gradient of `y ↦ a • f y`. The factor `a` comes out of both
integrals of the defining identity. -/
theorem weak_smul (a : ℝ) {f : Space → Space} {g : Space → (Space →L[ℝ] Space)}
    (h : IsWeakGradient f g) : IsWeakGradient (fun y => a • f y) (fun y => a • g y) := by
  refine ⟨h.1.smul a, h.2.1.smul a, fun φ hφ i => ?_⟩
  have e1 : ∀ y, φ y • (a • g y) (Breakdown.unitVector i) = a • (φ y • g y (Breakdown.unitVector i)) := fun y => by
    rw [smul_apply, smul_comm]
  have e2 : ∀ y, fderiv ℝ φ y (Breakdown.unitVector i) • a • f y = a • (fderiv ℝ φ y (Breakdown.unitVector i) • f y) :=
    fun y => smul_comm _ _ _
  simp only [e1, e2, integral_smul, h.2.2 φ hφ i, smul_neg]

/-- The zero map is a weak gradient of the zero field on `ℝ³`:
`IsWeakGradient (fun _ => 0) (fun _ => 0)`. -/
theorem weakGradient_zero :
    IsWeakGradient (fun _ => (0 : Space)) (fun _ => (0 : Space →L[ℝ] Space)) :=
  ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun φ _ i => by simp⟩

/-- If `IsWeakGradient f g` and `IsWeakGradient f' g'`, then `y ↦ g y + g' y` is a weak gradient of
`y ↦ f y + f' y`. The integrands of the defining identity are integrable, because a test
function and its derivative are continuous with compact support, so the integrals add. -/
theorem isWeakGradient_add {f f' : Space → Space} {g g' : Space → (Space →L[ℝ] Space)}
    (h : IsWeakGradient f g) (h' : IsWeakGradient f' g') :
    IsWeakGradient (fun y => f y + f' y) (fun y => g y + g' y) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun φ hφ i => ?_⟩
  have hd : Continuous (fun y => fderiv ℝ φ y (unitVector i)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector i)) := hφ.2.fderiv_apply (𝕜 := ℝ) _
  have a1 : Integrable (fun y => φ y • g y (unitVector i)) := by
    simpa using (h.2.1.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2).apply_continuousLinearMap
      (unitVector i)
  have a2 : Integrable (fun y => φ y • g' y (unitVector i)) := by
    simpa using (h'.2.1.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2).apply_continuousLinearMap
      (unitVector i)
  have b1 := h.1.integrable_smul_left_of_hasCompactSupport hd hds
  have b2 := h'.1.integrable_smul_left_of_hasCompactSupport hd hds
  simp only [add_apply, smul_add]
  rw [integral_add a1 a2, integral_add b1 b2, h.2.2 φ hφ i, h'.2.2 φ hφ i, neg_add]

end

open MeasureTheory Filter Topology ContinuousLinearMap in
open scoped ContDiff Convolution in
/-- A continuous linear functional `c : ℝ³ → ℝ` with `c (unitVector j) = 0` for every `j` is zero.
A linear map is determined by its values on a basis. -/
theorem clm_zero (c : Space →L[ℝ] ℝ) (h : ∀ j, c (unitVector j) = 0) : c = 0 := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_
  simpa [unitVector] using h i

open MeasureTheory Filter Topology ContinuousLinearMap in
open scoped ENNReal ContDiff Convolution in
/-- Two points `a`, `b` of `ℝ³` with `a 0 = b 0`, `a 1 = b 1` and `a 2 = b 2` are equal. -/
theorem space_ext {a b : Space} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i
  fin_cases i <;> assumption

open MeasureTheory Filter Topology Set Real in
open scoped ContDiff ENNReal NNReal Convolution in
/-- Let `H` be an almost everywhere strongly measurable map from `ℝ³` to the continuous bilinear
maps on `ℝ³` with values in `ℝ³`, with `y ↦ ∑ i, ∑ j, ‖H y (unitVector i) (unitVector j)‖ ^ 2`
integrable. Then for all `i`, `j` the entry `y ↦ H y (unitVector i) (unitVector j)` is in `L²`.
Its squared norm is at most the integrable double sum. -/
theorem memLp_col2 {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hH : AEStronglyMeasurable H volume)
    (h2 : Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖ ^ 2))
    (i j : Fin 3) : MemLp (fun y => H y (unitVector i) (unitVector j)) 2 volume := by
  have hm : AEStronglyMeasurable (fun y => H y (unitVector i) (unitVector j)) volume :=
    ((continuous_id.clm_apply continuous_const).clm_apply continuous_const).comp_aestronglyMeasurable hH
  refine (memLp_two_iff_integrable_sq_norm hm).2 (h2.mono' (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (Finset.single_le_sum (f := fun j' => ‖H y (unitVector i) (unitVector j')‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' => ∑ j' : Fin 3, ‖H y (unitVector i') (unitVector j')‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))

open MeasureTheory Matrix Set in
/-- For every index `i`, the coordinate function `y ↦ y i` on `ℝ³` is continuous. -/
theorem continuous_coord (i : Fin 3) : Continuous fun y : Space => y i := by fun_prop

open MeasureTheory Real in
open scoped ContDiff in
/-- Two continuous linear maps `L`, `L'` from `ℝ³` to a real normed space with
`L (unitVector i) = L' (unitVector i)` for every index `i` are equal. The three vectors
`unitVector i` form a basis of `ℝ³`. -/
theorem clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L L' : Space →L[ℝ] E}
    (h : ∀ i, L (unitVector i) = L' (unitVector i)) : L = L' :=
  ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => by
    simpa [unitVector] using h i)

open MeasureTheory Real in
open scoped ContDiff ENNReal in
/-- If `ξ : ℝ³ → ℝ` has compact support, then its gradient `gradientAt ξ` has compact support. The
gradient vanishes where the derivative of `ξ` vanishes, and the derivative has compact support. -/
theorem grad_support {ξ : Space → ℝ} (hc : HasCompactSupport ξ) : HasCompactSupport (gradientAt ξ) := by
  refine (hc.fderiv (𝕜 := ℝ)).mono fun y hy => ?_
  intro h0
  apply hy
  simp [gradientAt, h0]

open MeasureTheory Real in
open scoped ContDiff ENNReal FourierTransform in
/-- Let `g` map `ℝ³` to a normed group and let `C`, `β` be real. If `‖g ξ‖ ≤ C * ‖ξ‖ ^ β` for every
`ξ ≠ 0`, then `‖‖g ξ‖ ^ 2‖ ≤ C ^ 2 * ‖ξ‖ ^ (2 * β)` for every `ξ ≠ 0`. The hypothesis is
squared, and `(‖ξ‖ ^ β) ^ 2 = ‖ξ‖ ^ (2 * β)`. -/
theorem sq_bound {E : Type*} [NormedAddCommGroup E] {g : Space → E} {C β : ℝ}
    (hC : ∀ ξ : Space, ξ ≠ 0 → ‖g ξ‖ ≤ C * ‖ξ‖ ^ β) :
    ∀ ξ : Space, ξ ≠ 0 → ‖‖g ξ‖ ^ 2‖ ≤ C ^ 2 * ‖ξ‖ ^ (2 * β) := by
  intro ξ hξ
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [Real.norm_of_nonneg (by positivity), mul_comm 2 β, Real.rpow_mul hpos.le, Real.rpow_two, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC ξ hξ) 2

open MeasureTheory Real LineDeriv in
open scoped ContDiff ENNReal SchwartzMap FourierTransform in
/-- For every `ξ` in `ℝ³`, `∑ j, inner ℝ ξ (unitVector j) * inner ℝ ξ (unitVector j) = ‖ξ‖ ^ 2`.
Each inner product is the coordinate `ξ j`. -/
theorem sum_sq_inner (ξ : Space) :
    ∑ j : Fin 3, inner ℝ ξ (unitVector j) * inner ℝ ξ (unitVector j) = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [unitVector, EuclideanSpace.inner_single_right, sq]

section

open MeasureTheory Set
open scoped ContDiff

/-- For every `y` in `ℝ³`, `‖y‖ ≤ |y 0| + |y 1| + |y 2|`. By the triangle inequality on the
expansion of `y` in the three unit vectors. -/
theorem norm_le_coords (y : Space) : ‖y‖ ≤ |y 0| + |y 1| + |y 2| := by
  have h : y = ∑ j : Fin 3, y j • Breakdown.unitVector j := by
    ext i; fin_cases i <;> simp [Breakdown.unitVector, Fin.sum_univ_three]
  conv_lhs => rw [h]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [Fin.sum_univ_three, norm_smul, Breakdown.unitVector]

/-- For every index `i` and every real `c`, `EuclideanSpace.single i c = c • unitVector i` in `ℝ³`:
the vector with coordinate `i` equal to `c` and the two others zero. -/
theorem single_eq (i : Fin 3) (c : ℝ) : EuclideanSpace.single i c = c • unitVector i := by
  ext j; fin_cases i <;> fin_cases j <;> simp [unitVector]

end

open MeasureTheory Set in
open scoped ENNReal in
/-- The operator norm of a continuous linear map `A : ℝ³ → ℝ³` is at most
`∑ i, ‖A (unitVector i)‖`. This is `opNorm_le_sum` for maps into `ℝ³`. -/
theorem norm_le_sum (A : Space →L[ℝ] Space) : ‖A‖ ≤ ∑ i : Fin 3, ‖A (Breakdown.unitVector i)‖ :=
  opNorm_le_sum A

open MeasureTheory Set Filter in
open scoped ContDiff ENNReal Topology in
/-- For every `g : ℝ³ → ℝ` and all `x`, `w` in `ℝ³`,
`⟪gradientAt g x, w⟫ = ∑ i, fderiv ℝ g x (unitVector i) * w i`. -/
theorem inner_gradientAt (g : Space → ℝ) (x w : Space) :
    inner ℝ (gradientAt g x) w = ∑ i : Fin 3, fderiv ℝ g x (unitVector i) * w i := by
  simp [gradientAt, sum_inner, real_inner_smul_left, unitVector, EuclideanSpace.inner_single_left]

section

open MeasureTheory Set Real

/-- For `a > 0`, `γ ≥ 0` and every `z` in `ℝ³`, `(1 + ‖z‖ / a) ^ (-γ) ≤ 1`. The base is at least
one and the exponent is at most zero. -/
theorem weight_le_one_of_pos {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (z : Space) :
    (1 + ‖z‖ / a) ^ (-γ) ≤ 1 := by
  have h0 : 0 ≤ ‖z‖ / a := div_nonneg (norm_nonneg z) ha.le
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

/-- For `a > 0`, every real `γ` and every `z` in `ℝ³`, `0 ≤ (1 + ‖z‖ / a) ^ (-γ)`. -/
theorem weight_nonneg_of_pos {a : ℝ} (ha : 0 < a) (γ : ℝ) (z : Space) :
    0 ≤ (1 + ‖z‖ / a) ^ (-γ) :=
  Real.rpow_nonneg (by positivity) _

end

section

open MeasureTheory Set Real
open scoped ContDiff

/-- For `W : ℝ → ℝ³ → ℝ³` and every real `s`, the slice `W s` is the composition of the map
`z ↦ W z.1 z.2` on `ℝ × ℝ³` with the embedding `y ↦ (s, y)`. -/
theorem slice_eq_comp (W : ℝ → Space → Space) (s : ℝ) :
    W s = (fun z : ℝ × Space => W z.1 z.2) ∘ (fun y : Space => (s, y)) := rfl

/-- For every real `c`, every field `f : ℝ³ → ℝ³` and every point `x`,
`divergenceAt (fun y => c • f y) x = c * divergenceAt f x`. -/
theorem divergenceAt_scale (c : ℝ) (f : Space → Space) (x : Space) :
    divergenceAt (fun y => c • f y) x = c * divergenceAt f x := by
  have hf : (fun y => c • f y) = c • f := rfl
  rw [hf]
  simp [divergenceAt, fderiv_const_smul_field, Finset.mul_sum]

/-- For every real `c`, every function `p : ℝ³ → ℝ` and every point `x`,
`gradientAt (fun y => c * p y) x = c • gradientAt p x`. No differentiability is asked: for `c ≠ 0` the
multiple is differentiable at `x` exactly when `p` is, and Lean's derivative of a function that is not
differentiable is zero. -/
theorem gradientAt_mul (c : ℝ) (p : Space → ℝ) (x : Space) :
    gradientAt (fun y => c * p y) x = c • gradientAt p x := by
  have hf : (fun y => c * p y) = c • p := rfl
  rw [hf]
  simp [gradientAt, fderiv_const_smul_field, Finset.smul_sum, smul_smul]

/-- For a linear isometry `R` of `ℝ³` and a continuous linear map `L : ℝ³ → ℝ³`,
`∑ i, (R (L (R.symm (unitVector i)))) i = ∑ i, (L (unitVector i)) i`: conjugation by `R` keeps
the trace. Both sums are the trace of `L`, in the standard basis and in its image under
`R.symm`. -/
theorem sum_rot (R : Breakdown.Space ≃ₗᵢ[ℝ] Breakdown.Space) (L : Breakdown.Space →L[ℝ] Breakdown.Space) :
    ∑ i : Fin 3, (R (L (R.symm (Breakdown.unitVector i)))) i = ∑ i : Fin 3, (L (Breakdown.unitVector i)) i := by
  have key : ∀ b : OrthonormalBasis (Fin 3) ℝ Breakdown.Space,
      ∑ i, inner ℝ (b i) (L (b i)) = LinearMap.trace ℝ Breakdown.Space (L : Breakdown.Space →ₗ[ℝ] Breakdown.Space) := fun b =>
    (LinearMap.trace_eq_sum_inner (L : Breakdown.Space →ₗ[ℝ] Breakdown.Space) b).symm
  have e : ∀ (v : Breakdown.Space) (i : Fin 3), v i = inner ℝ (Breakdown.unitVector i) v := by
    intro v i
    simp [Breakdown.unitVector, EuclideanSpace.inner_single_left]
  have h1 : ∑ i : Fin 3, (L (Breakdown.unitVector i)) i = ∑ i, inner ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
      (L ((EuclideanSpace.basisFun (Fin 3) ℝ) i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.basisFun_apply, e (L (Breakdown.unitVector i)) i]
    rfl
  have h2 : ∑ i : Fin 3, (R (L (R.symm (Breakdown.unitVector i)))) i =
      ∑ i, inner ℝ (((EuclideanSpace.basisFun (Fin 3) ℝ).map R.symm) i)
        (L (((EuclideanSpace.basisFun (Fin 3) ℝ).map R.symm) i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, e (R (L (R.symm (Breakdown.unitVector i)))) i,
      ← LinearIsometryEquiv.inner_map_map R.symm]
    simp [Breakdown.unitVector]
  rw [h1, h2, key, key]

end

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal

/-- The first standard basis vector `unitVector 0` of `ℝ³` has norm one. -/
theorem norm_unitVector_zero : ‖unitVector 0‖ = 1 := norm_unitVector 0

/-- Every `y` in `ℝ³` is the sum of its coordinates times the standard basis vectors:
`∑ i, y i • unitVector i = y`. -/
theorem sum_coord (y : Space) : ∑ i, y i • unitVector i = y := Eq.symm (vec_expand y)

/-- For a continuous linear functional `L : ℝ³ → ℝ` and every `v` in `ℝ³`,
`∑ i, L (unitVector i) * v i = L v`. By linearity, after expanding `v` in the standard basis. -/
theorem clm_sum_coord (L : Space →L[ℝ] ℝ) (v : Space) :
    ∑ i : Fin 3, L (unitVector i) * v i = L v := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, unitVector, mul_comm]

end

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal NNReal

/-- The operator norm of a continuous linear map `L : ℝ³ → ℝ³` is at most
`√(∑ i, ‖L (unitVector i)‖ ^ 2)`. Each `v` is expanded in the three unit vectors, then
Cauchy-Schwarz is applied to the three terms. -/
theorem opNorm_le_cols (L : Space →L[ℝ] Space) :
    ‖L‖ ≤ Real.sqrt (∑ i, ‖L (Breakdown.unitVector i)‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  have hv : v = ∑ i, v i • Breakdown.unitVector i := by
    simpa [Breakdown.unitVector] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm
  calc ‖L v‖ = ‖∑ i, v i • L (Breakdown.unitVector i)‖ := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i • L (Breakdown.unitVector i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖v i‖ * ‖L (Breakdown.unitVector i)‖ := by simp only [norm_smul]
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖L (Breakdown.unitVector i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [EuclideanSpace.norm_eq v, mul_comm]

/-- If `x` in `ℝ³` does not lie in the closed ball of radius `2 * r` about `0`, then `2 * r ≤ ‖x‖`.
-/
theorem outside_ball {r : ℝ} {x : Space}
    (hx : x ∉ Metric.closedBall (0 : Space) (2 * r)) : 2 * r ≤ ‖x‖ := by
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- For a linear isometry `R` of `ℝ³`, every `η` in `ℝ³` and every index `i`,
`R η i = ∑ j, R (unitVector j) i * η j`. The vector `η` is expanded in the three unit vectors,
and `R` is linear. -/
theorem apply_eq_sum (R : Space ≃ₗᵢ[ℝ] Space) (η : Space) (i : Fin 3) :
    R η i = ∑ j : Fin 3, R (Breakdown.unitVector j) i * η j := by
  have hη : η = ∑ j : Fin 3, η j • Breakdown.unitVector j := by
    ext k; simp [Breakdown.unitVector, Pi.single_apply]
  conv_lhs => rw [hη]
  simp [map_sum, map_smul, mul_comm]

open MeasureTheory Set Real in
open scoped ENNReal ContDiff FourierTransform SchwartzMap in
/-- If `f : ℝ³ → ℝ³` is continuous, then for every index `j` the component `y ↦ f y j` is
continuous. -/
theorem continuous_component {f : Space → Space} (hf : Continuous f) (j : Fin 3) : Continuous (fun y => f y j) :=
  (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hf)

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal FourierTransform Topology in
/-- For every `ξ` in `ℝ³`, the sum over the three coordinates of `(ξ i : ℂ) * (ξ i : ℂ)` is the real
number `‖ξ‖ ^ 2` seen in `ℂ`. The squared norm is the sum of the squares of the coordinates. -/
theorem sum_sq_ofReal (ξ : Space) :
    ∑ i, ((ξ i : ℝ) : ℂ) * ((ξ i : ℝ) : ℂ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  push_cast
  ring

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology

/-- If the vector field `ψ` on `ℝ³` has compact support, then its divergence `divergenceAt ψ` has
compact support. The divergence is a linear function of the derivative of `ψ`, and the
derivative has compact support. -/
theorem hasCompactSupport_divergence_field {ψ : Space → Space} (hc : HasCompactSupport ψ) :
    HasCompactSupport (divergenceAt ψ) := by
  show HasCompactSupport
    ((fun A : Space →L[ℝ] Space => ∑ i : Fin 3, A (unitVector i) i) ∘ fderiv ℝ ψ)
  exact (hc.fderiv (𝕜 := ℝ)).comp_left (by simp)

/-- For `a` in `ℝ³` and reals `m i j` with `|m i j| ≤ K` for all indices `i`, `j`,
`|∑ i, ∑ j, a i * a j * m i j| ≤ 9 * K * ‖a‖ ^ 2`. Each of the nine terms is at most
`K * ‖a‖ ^ 2` in absolute value, because `|a i| ≤ ‖a‖`. -/
theorem abs_quadratic_form_le (a : Space) (m : Fin 3 → Fin 3 → ℝ) {K : ℝ}
    (hm : ∀ i j, |m i j| ≤ K) : |∑ i, ∑ j, a i * a j * m i j| ≤ 9 * K * ‖a‖ ^ 2 := by
  have ha : ∀ i, |a i| ≤ ‖a‖ := fun i => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le a i
  have ht : ∀ i j, |a i * a j * m i j| ≤ K * ‖a‖ ^ 2 := fun i j => by
    rw [abs_mul, abs_mul]
    calc |a i| * |a j| * |m i j| ≤ ‖a‖ * ‖a‖ * K := by
          gcongr
          · exact ha i
          · exact ha j
          · exact hm i j
      _ = K * ‖a‖ ^ 2 := by ring
  calc |∑ i, ∑ j, a i * a j * m i j| ≤ ∑ i, ∑ j, |a i * a j * m i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, K * ‖a‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = 9 * K * ‖a‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring

/-- For a linear isometric equivalence `R` of `ℝ³` and every real `ρ`, the preimage of the ball
`Metric.ball 0 ρ` under the inverse `R.symm` is the same ball. -/
theorem ballPreimageRot (R : Space ≃ₗᵢ[ℝ] Space) (ρ : ℝ) :
    (R.symm : Space → Space) ⁻¹' Metric.ball 0 ρ = Metric.ball 0 ρ := by
  ext y
  simp [Metric.mem_ball, dist_zero_right]

end

section

open MeasureTheory Set Real Filter Topology

/-- For a decidable proposition `c` and an index `i`, the map `q ↦ if c then q.2 i else 0` on
`ℝ × ℝ³` is continuous. The proposition `c` does not depend on `q`. -/
theorem coordIf_continuous (c : Prop) [Decidable c] (i : Fin 3) :
    Continuous (fun q : ℝ × Space => if c then q.2 i else 0) :=
  continuous_if_const c (fun _ => by fun_prop) (fun _ => continuous_const)

/-- For every `y` in `ℝ³` and every index `m`, `|y m| ≤ ‖y‖`. -/
theorem coord_abs_le (y : Space) (m : Fin 3) : |y m| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y m

end

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal ContDiff FourierTransform in
/-- For `v` in `ℝ³` and a real `c`, if `‖v i‖ ≤ c` for every coordinate `i`, then `‖v‖ ≤ 3 * c`.
The sum of the three squares is at most `3 * c ^ 2`, which is at most `(3 * c) ^ 2`. -/
theorem norm_le_three (v : Space) (c : ℝ) (h : ∀ i, ‖v i‖ ≤ c) : ‖v‖ ≤ 3 * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * c)]
  refine Real.sqrt_le_sqrt ?_
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have n0 := norm_nonneg (v 0)
  have n1 := norm_nonneg (v 1)
  have n2 := norm_nonneg (v 2)
  nlinarith [mul_le_mul h0 h0 n0 hc, mul_le_mul h1 h1 n1 hc, mul_le_mul h2 h2 n2 hc]

open MeasureTheory Set Real Filter Topology Metric in
open scoped ContDiff in
/-- For `v`, `w` in `ℝ³` and every index `j`, `|v j - w j| ≤ dist v w`. A coordinate of `v - w` is
at most its norm in absolute value. -/
theorem coord_le_dist (v w : Space) (j : Fin 3) : |v j - w j| ≤ dist v w := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (v - w) j
  rwa [Real.norm_eq_abs, PiLp.sub_apply] at this

open MeasureTheory Set Real LineDeriv FourierTransform SchwartzMap in
open scoped ContDiff ENNReal SchwartzMap FourierTransform in
/-- For every `ξ` in `ℝ³`, `∑ k, (ξ k) ^ 2 = ‖ξ‖ ^ 2`. -/
theorem sum_sq_coord (ξ : Space) : ∑ k : Fin 3, (ξ k) ^ 2 = ‖ξ‖ ^ 2 := Eq.symm (EuclideanSpace.real_norm_sq_eq ξ)

open Set Metric in
open scoped ContDiff NNReal Topology in
/-- For every `y` in `ℝ³`, `‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2`. -/
theorem norm_sq_three (y : Space) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

section

open scoped ContDiff

/-- The divergence of the identity field `z ↦ z` of `ℝ³` is `3` at every point `y`. -/
theorem div_id (y : Space) : divergenceAt (fun z : Space => z) y = 3 := by
  unfold divergenceAt
  rw [fderiv_fun_id]
  simp [unitVector]

/-- Let `G` be a real normed space, `f : ℝ³ → G` and `F : ℝ × ℝ³ → G`. Assume
`f (s • v) = s ^ 2 • F (s, v)` for all `s > 0` and `v ≠ 0`. If `s > 0`, `w ≠ 0` and `F` is
differentiable at `(s, s⁻¹ • w)`, then `f` has at `w` the Fréchet derivative
`v ↦ s ^ 2 • fderiv ℝ F (s, s⁻¹ • w) (0, s⁻¹ • v)`, by the chain rule near `w`. -/
theorem scaled_hasFDerivAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Breakdown.Space → G} {F : ℝ × Breakdown.Space → G}
    (hscale : ∀ s : ℝ, 0 < s → ∀ v : Breakdown.Space, v ≠ 0 → f (s • v) = (s ^ 2) • F (s, v))
    {s : ℝ} (hs : 0 < s) {w : Breakdown.Space} (hw : w ≠ 0) (hd : DifferentiableAt ℝ F (s, s⁻¹ • w)) :
    HasFDerivAt f ((s ^ 2) • (fderiv ℝ F (s, s⁻¹ • w)).comp
      ((0 : Breakdown.Space →L[ℝ] ℝ).prod (s⁻¹ • ContinuousLinearMap.id ℝ Breakdown.Space))) w := by
  have hT : HasFDerivAt (fun w' : Breakdown.Space => (s, s⁻¹ • w'))
      ((0 : Breakdown.Space →L[ℝ] ℝ).prod (s⁻¹ • ContinuousLinearMap.id ℝ Breakdown.Space)) w :=
    (hasFDerivAt_const s w).prodMk ((hasFDerivAt_id w).const_smul s⁻¹)
  have h1 := (hd.hasFDerivAt.comp w hT).const_smul (s ^ 2)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
  have hv : s⁻¹ • w' ≠ 0 := smul_ne_zero (inv_ne_zero hs.ne') hw'
  have := hscale s hs (s⁻¹ • w') hv
  rw [smul_inv_smul₀ hs.ne'] at this
  rw [this]
  rfl

/-- For every `s > 0`, the continuous linear map `v ↦ (0, s⁻¹ • v)` from `ℝ³` to `ℝ × ℝ³` has
operator norm at most `s⁻¹`. The norm of `(0, s⁻¹ • v)` in the product is `s⁻¹ * ‖v‖`. -/
theorem scaleT_norm (s : ℝ) (hs : 0 < s) :
    ‖(0 : Space →L[ℝ] ℝ).prod (s⁻¹ • ContinuousLinearMap.id ℝ Space)‖ ≤ s⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hs.le) (fun v => ?_)
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  have ha : |s| = s := abs_of_pos hs
  simp [norm_smul, ha]
  positivity

/-- For nonzero `z`, `w` in `ℝ³`, `‖‖z‖⁻¹ • z - ‖w‖⁻¹ • w‖ ≤ 2 * ‖z - w‖ / ‖z‖`. The difference
of the unit vectors is `‖z‖⁻¹ • ((z - w) + (‖w‖ - ‖z‖) • (‖w‖⁻¹ • w))`, and
`|‖w‖ - ‖z‖| ≤ ‖z - w‖`. -/
theorem unit_sub_le {z w : Space} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖‖z‖⁻¹ • z - ‖w‖⁻¹ • w‖ ≤ 2 * ‖z - w‖ / ‖z‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e : ‖z‖⁻¹ • z - ‖w‖⁻¹ • w = ‖z‖⁻¹ • ((z - w) + (‖w‖ - ‖z‖) • (‖w‖⁻¹ • w)) := by
    rw [smul_add, smul_smul, smul_smul, smul_sub]
    have : ‖z‖⁻¹ * (‖w‖ - ‖z‖) * ‖w‖⁻¹ = ‖z‖⁻¹ - ‖w‖⁻¹ := by field_simp
    rw [this, sub_smul]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz']
  have h1 : ‖(z - w) + (‖w‖ - ‖z‖) • (‖w‖⁻¹ • w)‖ ≤ 2 * ‖z - w‖ := by
    refine (norm_add_le _ _).trans ?_
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
    have := abs_norm_sub_norm_le w z
    rw [norm_sub_rev w z] at this
    linarith
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hz'.le)

/-- For every `s > 0`, every `y` in `ℝ³` and every index `i`, `(s • y) i / ‖s • y‖ = y i / ‖y‖`.
The positive factor `s` cancels. -/
theorem coord_div_smul (s : ℝ) (hs : 0 < s) (y : Space) (i : Fin 3) : (s • y) i / ‖s • y‖ = y i / ‖y‖ := by
  simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_div_mul_left _ _ hs.ne'

/-- The divergence of a constant vector field on `ℝ³` is zero at every point:
`divergenceAt (fun _ => v) y = 0`. -/
theorem div_const (v : Space) (y : Space) : divergenceAt (fun _ : Space => v) y = 0 := by
  unfold divergenceAt
  simp

/-- For every field `F : ℝ³ → ℝ³`, every point `y` and every vector `v`, adding the constant `v` to
`F` does not change the divergence: `divergenceAt (fun z => F z + v) y = divergenceAt F y`. -/
theorem div_add_const {F : Space → Space} {y : Space} (v : Space) :
    divergenceAt (fun z => F z + v) y = divergenceAt F y := by
  unfold divergenceAt
  rw [fderiv_add_const]

/-- For every `y` in `ℝ³`, `y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = ‖y‖ ^ 2`. -/
theorem coords_sq (y : Space) : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, sq]

end

end Breakdown

namespace Breakdown.Coercive.Internal

open MeasureTheory Set Filter Topology in
open scoped ContDiff ENNReal in
/-- For every `w` in `ℝ³`, every `c : ℝ³ → ℝ` and every `y`,
`⟪w, gradientAt c y⟫ = ∑ i, w i * fderiv ℝ c y (unitVector i)`. The inner product is taken term
by term in the sum that defines the gradient. -/
theorem inner_gradient (w : Space) (c : Space → ℝ) (y : Space) :
    inner ℝ w (gradientAt c y) = ∑ i : Fin 3, w i * fderiv ℝ c y (unitVector i) := by
  unfold gradientAt unitVector
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, EuclideanSpace.inner_single_right]
  simp [mul_comm]

end Breakdown.Coercive.Internal

namespace Breakdown

section

open MeasureTheory
open scoped ContDiff

/-- Let `E : Type` be a real normed space. The operator norm of a continuous linear map
`A : ℝ³ → E` is at most `∑ i, ‖A (unitVector i)‖`. This is `opNorm_le_sum`. -/
theorem norm_le_cols {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Space →L[ℝ] E) :
    ‖A‖ ≤ ∑ i : Fin 3, ‖A (unitVector i)‖ := opNorm_le_sum A

/-- Let `G` be a real normed space, `ρ > 0`, `f : ℝ³ → G` and `F : ℝ × ℝ³ → G`, with `f 0 = 0` and
`f (s • v) = s ^ 2 • F (s, v)` for `s > 0`, `v ≠ 0`. If `F` is differentiable with Lipschitz
derivative near each point of `[0, ρ] × {v | 1/2 ≤ ‖v‖ ≤ 1}`, then `f` is differentiable on the
ball `‖y‖ < ρ` and `fderiv ℝ f` is Lipschitz there. By compactness and scaling with `s = ‖y‖`. -/
theorem scaled_fderiv_slope {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Breakdown.Space → G} {F : ℝ × Breakdown.Space → G} {ρ : ℝ} (hρ : 0 < ρ) (hf0 : f 0 = 0)
    (hscale : ∀ s : ℝ, 0 < s → ∀ v : Breakdown.Space, v ≠ 0 → f (s • v) = (s ^ 2) • F (s, v))
    (hF : ∀ p ∈ Set.Icc 0 ρ ×ˢ (Metric.closedBall (0 : Breakdown.Space) 1 \ Metric.ball 0 (1 / 2)),
      ∃ U ∈ nhds p, (∀ q ∈ U, DifferentiableAt ℝ F q) ∧ ∃ K : NNReal, LipschitzOnWith K (fderiv ℝ F) U) :
    (∀ y ∈ Metric.ball (0 : Breakdown.Space) ρ, DifferentiableAt ℝ f y) ∧
      ∃ K : NNReal, LipschitzOnWith K (fderiv ℝ f) (Metric.ball 0 ρ) := by
  set C : Set (ℝ × Breakdown.Space) := Set.Icc 0 ρ ×ˢ (Metric.closedBall (0 : Breakdown.Space) 1 \ Metric.ball 0 (1 / 2)) with hC
  have hCc : IsCompact C := isCompact_Icc.prod ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  have hdiff : ∀ p ∈ C, DifferentiableAt ℝ F p := fun p hp => by
    obtain ⟨U, hU, hd, -⟩ := hF p hp
    exact hd p (mem_of_mem_nhds hU)
  have hloc : LocallyLipschitzOn C (fderiv ℝ F) := by
    intro p hp
    obtain ⟨U, hU, -, K, hK⟩ := hF p hp
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hCc
  obtain ⟨M, hM⟩ := hCc.exists_bound_of_continuousOn hL.continuousOn
  obtain ⟨N, hN⟩ := hCc.exists_bound_of_continuousOn
    (fun p hp => (hdiff p hp).continuousAt.continuousWithinAt : ContinuousOn F C)
  have hM0 : 0 ≤ M := by
    have h := hM (0, EuclideanSpace.single 0 1) ⟨⟨le_rfl, hρ.le⟩, by simp [Metric.mem_closedBall, Metric.mem_ball]; norm_num⟩
    exact (norm_nonneg _).trans h
  have memC : ∀ s w, 0 < s → s ≤ ρ → 1 / 2 * s ≤ ‖w‖ → ‖w‖ ≤ s → (s, s⁻¹ • w) ∈ C := by
    intro s w hs hsρ h1 h2
    refine ⟨⟨hs.le, hsρ⟩, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
      rw [inv_mul_le_iff₀ hs]
      linarith
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), not_lt]
      rw [le_inv_mul_iff₀ hs]
      linarith
  have hd0 : HasFDerivAt f (0 : Breakdown.Space →L[ℝ] G) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hbig : (fun h : Breakdown.Space => f (0 + h) - f 0 - (0 : Breakdown.Space →L[ℝ] G) h) =O[nhds 0] fun h => ‖h‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound N ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Breakdown.Space) hρ] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      simp only [zero_add, hf0, sub_zero, zero_apply, norm_pow, norm_norm]
      by_cases h0 : h = 0
      · simp [h0, hf0]
      have hs : 0 < ‖h‖ := norm_pos_iff.2 h0
      have e := hscale ‖h‖ hs (‖h‖⁻¹ • h) (smul_ne_zero (inv_ne_zero hs.ne') h0)
      rw [smul_inv_smul₀ hs.ne'] at e
      rw [e, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hN _ (memC _ _ hs hh.le (by linarith) le_rfl)) (by positivity)
    exact hbig.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by norm_num))
  have hat : ∀ s w, 0 < s → s ≤ ρ → 1 / 2 * s ≤ ‖w‖ → ‖w‖ ≤ s →
      fderiv ℝ f w = (s ^ 2) • (fderiv ℝ F (s, s⁻¹ • w)).comp
        ((0 : Breakdown.Space →L[ℝ] ℝ).prod (s⁻¹ • ContinuousLinearMap.id ℝ Breakdown.Space)) := by
    intro s w hs hsρ h1 h2
    have hw : w ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; linarith
    exact (scaled_hasFDerivAt hscale hs hw (hdiff _ (memC s w hs hsρ h1 h2))).fderiv
  have hbound : ∀ w, ‖w‖ < ρ → ‖fderiv ℝ f w‖ ≤ M * ‖w‖ := by
    intro w hw
    by_cases h0 : w = 0
    · rw [h0, hd0.fderiv]; simp
    have hs : 0 < ‖w‖ := norm_pos_iff.2 h0
    rw [hat ‖w‖ w hs hw.le (by linarith) le_rfl, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hs]
    calc ‖w‖ ^ 2 * ‖(fderiv ℝ F (‖w‖, ‖w‖⁻¹ • w)).comp
          ((0 : Breakdown.Space →L[ℝ] ℝ).prod (‖w‖⁻¹ • ContinuousLinearMap.id ℝ Breakdown.Space))‖
        ≤ ‖w‖ ^ 2 * (M * ‖w‖⁻¹) := by
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          exact mul_le_mul (hM _ (memC _ _ hs hw.le (by linarith) le_rfl)) (scaleT_norm _ hs) (norm_nonneg _) hM0
      _ = M * ‖w‖ := by field_simp
  have key : ∀ y z, ‖y‖ < ρ → ‖z‖ ≤ ‖y‖ → ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ (L + 4 * M) * ‖y - z‖ := by
    intro y z hy hzy
    by_cases hfar : ‖y‖ ≤ 2 * ‖y - z‖
    · calc ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ ‖fderiv ℝ f y‖ + ‖fderiv ℝ f z‖ := norm_sub_le _ _
        _ ≤ M * ‖y‖ + M * ‖z‖ := add_le_add (hbound y hy) (hbound z (lt_of_le_of_lt hzy hy))
        _ ≤ 4 * M * ‖y - z‖ := by nlinarith
        _ ≤ (L + 4 * M) * ‖y - z‖ := by gcongr; simp
    · push Not at hfar
      have hs : 0 < ‖y‖ := by have := norm_nonneg (y - z); linarith
      have hz1 : 1 / 2 * ‖y‖ ≤ ‖z‖ := by
        have := norm_sub_norm_le y z
        linarith
      rw [hat ‖y‖ y hs hy.le (by linarith) le_rfl, hat ‖y‖ z hs hy.le hz1 hzy, ← smul_sub,
        ← ContinuousLinearMap.sub_comp, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hs]
      have hyC := memC _ y hs hy.le (by linarith) le_rfl
      have hzC := memC _ z hs hy.le hz1 hzy
      have hLd := hL.dist_le_mul _ hyC _ hzC
      rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, ← smul_sub,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)] at hLd
      have hmax : max 0 (‖y‖⁻¹ * ‖y - z‖) = ‖y‖⁻¹ * ‖y - z‖ := max_eq_right (by positivity)
      rw [hmax] at hLd
      calc ‖y‖ ^ 2 * ‖(fderiv ℝ F (‖y‖, ‖y‖⁻¹ • y) - fderiv ℝ F (‖y‖, ‖y‖⁻¹ • z)).comp
            ((0 : Breakdown.Space →L[ℝ] ℝ).prod (‖y‖⁻¹ • ContinuousLinearMap.id ℝ Breakdown.Space))‖
          ≤ ‖y‖ ^ 2 * ((L * (‖y‖⁻¹ * ‖y - z‖)) * ‖y‖⁻¹) := by
            gcongr
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hLd (scaleT_norm _ hs) (norm_nonneg _) (by positivity))
        _ = L * ‖y - z‖ := by field_simp
        _ ≤ (L + 4 * M) * ‖y - z‖ := by gcongr; linarith
  refine ⟨fun y hy => ?_, Real.toNNReal (L + 4 * M), LipschitzOnWith.of_dist_le' fun y hy z hz => ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hy
    by_cases h0 : y = 0
    · rw [h0]; exact hd0.differentiableAt
    have hs : 0 < ‖y‖ := norm_pos_iff.2 h0
    exact (scaled_hasFDerivAt hscale hs h0 (hdiff _ (memC _ y hs hy.le (by linarith) le_rfl))).differentiableAt
  · rw [Metric.mem_ball, dist_zero_right] at hy hz
    rw [dist_eq_norm, dist_eq_norm]
    rcases le_total ‖z‖ ‖y‖ with h | h
    · exact key y z hy h
    · rw [← norm_neg, neg_sub, ← norm_neg (y - z), neg_sub]
      exact key z y hz h

/-- For every `y` in `ℝ³` and every index `i`, `|y i / ‖y‖| ≤ 1`, because `|y i| ≤ ‖y‖`. -/
theorem ratio_le (y : Space) (i : Fin 3) : |y i / ‖y‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (coord_abs_le y i) (norm_nonneg y)

end

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- For a continuous bilinear map `H` on `ℝ³` with values in `ℝ³`, as an element of
`Space →L[ℝ] Space →L[ℝ] Space`, and all indices `i`, `j`,
`‖H (unitVector i) (unitVector j)‖ ≤ ‖H‖`. -/
theorem apply_unit₂_le (H : Space →L[ℝ] Space →L[ℝ] Space) (i j : Fin 3) :
    ‖H (unitVector i) (unitVector j)‖ ≤ ‖H‖ := by
  simpa [norm_unitVector] using H.le_opNorm₂ (unitVector i) (unitVector j)

/-- Two continuous linear maps `A`, `B : ℝ³ → ℝ³` with `A (unitVector j) = B (unitVector j)` for
every `j` are equal. Every vector is a combination of the three unit vectors. -/
theorem ext_of_unit {A B : Space →L[ℝ] Space} (h : ∀ j, A (unitVector j) = B (unitVector j)) :
    A = B := clm_ext h

/-- For every `u` in `ℝ³` and every index `i`, `u i ^ 2 ≤ ‖u‖ ^ 2`. The square of a coordinate is
at most the sum of the three squares. -/
theorem coord_sq_le (u : Space) (i : Fin 3) : u i ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Let `E` be a real normed space. For a continuous linear map `G : ℝ³ → E` and every index `i`,
`‖G (unitVector i)‖ ≤ ‖G‖`. -/
theorem col_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Space →L[ℝ] E) (i : Fin 3) :
    ‖G (unitVector i)‖ ≤ ‖G‖ := by
  simpa [norm_unitVector] using G.le_opNorm (unitVector i)

/-- For a continuous linear functional `D : ℝ³ → ℝ`, vectors `P`, `Q` of `ℝ³` and families
`A`, `B : Fin 3 → ℝ³`, `|∑ l, D (unitVector l) * (⟪A l, Q⟫ - ⟪B l, P⟫)|` is at most
`‖D‖ * (√(∑ l, (‖A l‖ ^ 2 + ‖B l‖ ^ 2)) * √(‖P‖ ^ 2 + ‖Q‖ ^ 2))`. The sum is `D` applied to the
vector with coordinates `⟪A l, Q⟫ - ⟪B l, P⟫`, which are bounded by Cauchy-Schwarz. -/
theorem flux_sum_le (D : Space →L[ℝ] ℝ) (P Q : Space) (A B : Fin 3 → Space) :
    |∑ l : Fin 3, D (Breakdown.unitVector l) * (inner ℝ (A l) Q - inner ℝ (B l) P)|
      ≤ ‖D‖ * (Real.sqrt (∑ l : Fin 3, (‖A l‖ ^ 2 + ‖B l‖ ^ 2)) * Real.sqrt (‖P‖ ^ 2 + ‖Q‖ ^ 2)) := by
  set c : Fin 3 → ℝ := fun l => inner ℝ (A l) Q - inner ℝ (B l) P with hc
  have hsum : ∑ l : Fin 3, D (Breakdown.unitVector l) * c l = D (∑ l : Fin 3, c l • Breakdown.unitVector l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hcl : ∀ l, c l ^ 2 ≤ (‖A l‖ ^ 2 + ‖B l‖ ^ 2) * (‖P‖ ^ 2 + ‖Q‖ ^ 2) := by
    intro l
    have h1 : |c l| ≤ ‖A l‖ * ‖Q‖ + ‖B l‖ * ‖P‖ :=
      (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    have h2 : c l ^ 2 ≤ (‖A l‖ * ‖Q‖ + ‖B l‖ * ‖P‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (‖A l‖ * ‖P‖ - ‖B l‖ * ‖Q‖)]
  have hnorm : ‖∑ l : Fin 3, c l • Breakdown.unitVector l‖ = Real.sqrt (∑ l : Fin 3, c l ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp only [sum_unit_apply]
  have hle : ‖∑ l : Fin 3, c l • Breakdown.unitVector l‖
      ≤ Real.sqrt (∑ l : Fin 3, (‖A l‖ ^ 2 + ‖B l‖ ^ 2)) * Real.sqrt (‖P‖ ^ 2 + ‖Q‖ ^ 2) := by
    rw [hnorm, ← Real.sqrt_mul (Finset.sum_nonneg fun l _ => by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hcl l
  show |∑ l : Fin 3, D (Breakdown.unitVector l) * c l| ≤ _
  rw [hsum, ← Real.norm_eq_abs]
  exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))

/-- For a continuous linear map `A : ℝ³ → ℝ³` and indices `i`, `c`, the coordinate `c` of the
adjoint of `A` applied to `unitVector i` is the coordinate `i` of `A (unitVector c)`. Both
sides are inner products with basis vectors, and the adjoint moves across the inner product. -/
theorem adjoint_entry (A : Space →L[ℝ] Space) (i c : Fin 3) :
    (ContinuousLinearMap.adjoint A (unitVector i)) c = A (unitVector c) i := by
  rw [coord_inner, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, ← coord_inner]

end

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- For a continuous linear map `G : ℝ³ → ℝ³` and all indices `j`, `i`,
`|G (unitVector j) i| ≤ ‖G‖`. A coordinate is at most the norm of the vector, and
`‖G (unitVector j)‖ ≤ ‖G‖`. -/
theorem entry_abs_le (G : Space →L[ℝ] Space) (j i : Fin 3) : |G (unitVector j) i| ≤ ‖G‖ := by
  refine (coord_abs_le _ i).trans ?_
  have := G.le_opNorm (unitVector j)
  rwa [norm_unitVector, mul_one] at this

open MeasureTheory Filter Topology in
open scoped ENNReal ContDiff in
/-- For a finite set `s` of indices, if `IsWeakGradient (f i) (g i)` for every `i ∈ s`, then
`y ↦ ∑ i ∈ s, g i y` is a weak gradient of `y ↦ ∑ i ∈ s, f i y`. By induction on `s`, from the
zero field and the sum of two fields. -/
theorem weak_finsetSum {ι : Type*} (s : Finset ι) {f : ι → Space → Space}
    {g : ι → Space → (Space →L[ℝ] Space)} (h : ∀ i ∈ s, IsWeakGradient (f i) (g i)) :
    IsWeakGradient (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weakGradient_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isWeakGradient_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

open MeasureTheory Real in
/-- For a continuous linear map `A : ℝ³ → ℝ³` and every `w` in `ℝ³`,
`∑ k, w k • A (unitVector k) = A w`. This is `clm_expand`, read from right to left. -/
theorem sum_units (A : Space →L[ℝ] Space) (w : Space) : ∑ k : Fin 3, w k • A (unitVector k) = A w :=
  Eq.symm (clm_expand A w)

open MeasureTheory Set Real in
/-- Let `H` be an almost everywhere strongly measurable map from `ℝ³` to the continuous bilinear
maps on `ℝ³` with values in `ℝ³`, with `y ↦ ∑ i, ∑ j, ‖H y (unitVector i) (unitVector j)‖ ^ 2`
integrable. Then `H` is locally integrable. The norm of `H y` is at most the sum of the norms
of its nine entries, each of which is in `L²` and hence locally integrable. -/
theorem loc_H {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hH : AEStronglyMeasurable H volume)
    (h2 : Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖ ^ 2)) :
    LocallyIntegrable H volume := by
  have hS : LocallyIntegrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖) volume :=
    locallyIntegrable_finsetSum _ fun i _ => locallyIntegrable_finsetSum _ fun j _ =>
      (memLp_col2 hH h2 i j).norm.locallyIntegrable (by norm_num)
  refine hS.mono hH (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact (opNorm_le_sum (H y)).trans (Finset.sum_le_sum fun i _ => opNorm_le_sum (H y (unitVector i)))

section

open MeasureTheory Set Real
open scoped ContDiff

/-- For a continuous linear functional `L : ℝ³ → ℝ` and every `v` in `ℝ³`,
`L v = ⟪∑ i, L (unitVector i) • unitVector i, v⟫`: `L` is the inner product with the vector
whose coordinates are the values of `L` on the unit vectors. -/
theorem apply_eq_inner (L : Space →L[ℝ] ℝ) (v : Space) :
    L v = inner ℝ (∑ i : Fin 3, L (unitVector i) • unitVector i) v := by
  conv_lhs => rw [vec_expand v]
  simp only [map_sum, map_smul, sum_inner, inner_smul_left, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [unitVector, EuclideanSpace.inner_single_left, mul_comm]

/-- For every `v : ℝ³ → ℝ³` and every point `x`, the Laplacian `sumSecondPartialsAt v x` satisfies
`‖sumSecondPartialsAt v x‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 v x‖`. Each of the three terms of the sum
has norm at most `‖iteratedFDeriv ℝ 2 v x‖`, because `‖unitVector i‖ = 1`. -/
theorem norm_sumSecondPartialsAt_le (v : Space → Space) (x : Space) :
    ‖sumSecondPartialsAt v x‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 v x‖ := by
  have key : ∀ i : Fin 3,
      ‖iteratedFDeriv ℝ 2 v x ![unitVector i, unitVector i]‖ ≤ ‖iteratedFDeriv ℝ 2 v x‖ := by
    intro i
    have h := (iteratedFDeriv ℝ 2 v x).le_opNorm ![unitVector i, unitVector i]
    simpa [Fin.prod_univ_two, norm_unitVector] using h
  unfold sumSecondPartialsAt
  rw [Fin.sum_univ_three]
  have h3 := norm_add₃_le (E := Space)
    (a := iteratedFDeriv ℝ 2 v x ![unitVector 0, unitVector 0])
    (b := iteratedFDeriv ℝ 2 v x ![unitVector 1, unitVector 1])
    (c := iteratedFDeriv ℝ 2 v x ![unitVector 2, unitVector 2])
  linarith [key 0, key 1, key 2]

end

open MeasureTheory Set Real Filter Topology in
open scoped ContDiff in
/-- For every `p : ℝ³ → ℝ` and every point `z`, `‖fderiv ℝ p z‖ ≤ ‖gradientAt p z‖`. The derivative
acts as `v ↦ inner ℝ (gradientAt p z) v`, and the Cauchy-Schwarz inequality applies. -/
theorem norm_fderiv_le (p : Space → ℝ) (z : Space) :
    ‖fderiv ℝ p z‖ ≤ ‖Breakdown.gradientAt p z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv : v = v 0 • Breakdown.unitVector 0 + v 1 • Breakdown.unitVector 1 + v 2 • Breakdown.unitVector 2 := by
    ext i; fin_cases i <;> simp [unitVector_apply]
  have key : fderiv ℝ p z v = inner ℝ (Breakdown.gradientAt p z) v := by
    have hr : inner ℝ (Breakdown.gradientAt p z) v = fderiv ℝ p z (Breakdown.unitVector 0) * v 0 +
        fderiv ℝ p z (Breakdown.unitVector 1) * v 1 + fderiv ℝ p z (Breakdown.unitVector 2) * v 2 := by
      simp [Breakdown.gradientAt, Fin.sum_univ_three, inner_add_left, inner_smul_left, Breakdown.unitVector,
        EuclideanSpace.inner_single_left]
    rw [hr]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  rw [key, Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- For a continuous bilinear map `H` on `ℝ³` with values in `ℝ³`, as an element of
`Space →L[ℝ] Space →L[ℝ] Space`, and all indices `m`, `a`, `b`,
`|H (unitVector m) (unitVector a) b| ≤ ‖H‖`. The entry is at most `‖H (unitVector m)‖ ≤ ‖H‖`. -/
theorem apply2_le (H : Space →L[ℝ] Space →L[ℝ] Space) (m a b : Fin 3) :
    |H (unitVector m) (unitVector a) b| ≤ ‖H‖ := by
  refine (entry_abs_le _ a b).trans ?_
  have := H.le_opNorm (unitVector m)
  rwa [norm_unitVector, mul_one] at this

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- A coordinate of a sum is the sum of the coordinates: for `v : Fin 3 → ℝ³` and an index `x`,
`(∑ j, v j) x = ∑ j, v j x`. -/
theorem sum_coord_apply (v : Fin 3 → Space) (x : Fin 3) : (∑ j, v j) x = ∑ j, v j x :=
  map_sum (EuclideanSpace.proj x : Space →L[ℝ] ℝ) v Finset.univ

open MeasureTheory Set Filter in
open scoped ENNReal ContDiff Topology in
/-- For a continuous linear map `L : ℝ³ → ℝ³` and `h` in `ℝ³`,
`‖L h‖ ^ 2 ≤ ‖h‖ ^ 2 * ∑ i, ‖L (unitVector i)‖ ^ 2`. -/
theorem norm_clm_apply_sq_le (L : Space →L[ℝ] Space) (h : Space) :
    ‖L h‖ ^ 2 ≤ ‖h‖ ^ 2 * ∑ i : Fin 3, ‖L (Breakdown.unitVector i)‖ ^ 2 := by
  have hh : h = ∑ i : Fin 3, h i • Breakdown.unitVector i := by
    ext j
    simp [Breakdown.unitVector, Pi.single_apply]
  have h1 : ‖L h‖ ≤ ∑ i : Fin 3, |h i| * ‖L (Breakdown.unitVector i)‖ := by
    conv_lhs => rw [hh]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have h2 : (∑ i : Fin 3, |h i| * ‖L (Breakdown.unitVector i)‖) ^ 2 ≤
      (∑ i : Fin 3, |h i| ^ 2) * ∑ i : Fin 3, ‖L (Breakdown.unitVector i)‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ‖h‖ ^ 2 = ∑ i : Fin 3, |h i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  rw [h3]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open Filter in
open scoped ContDiff Topology in
/-- `f` has slope at most `K` on the set `s`: `‖f z - f w‖ ≤ K * ‖z - w‖` for all `z`, `w` in `s`.
-/
def SlopeBoundOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space → E) (K : ℝ) (s : Set Space) : Prop :=
  ∀ z ∈ s, ∀ w ∈ s, ‖f z - f w‖ ≤ K * ‖z - w‖

/-- A slope bound holds with every larger constant: `SlopeBoundOn f K s` and `K ≤ K'` give
`SlopeBoundOn f K' s`. -/
theorem SlopeBoundOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    {K K' : ℝ} {s : Set Space} (h : SlopeBoundOn f K s) (hK : K ≤ K') : SlopeBoundOn f K' s :=
  fun z hz w hw => (h z hz w hw).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

/-- Slope bounds add: if `f` has slope at most `K1` and `g` at most `K2` on `s`, then `f + g` has
slope at most `K1 + K2` on `s`. -/
theorem SlopeBoundOn.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Space → E}
    {K1 K2 : ℝ} {s : Set Space} (hf : SlopeBoundOn f K1 s) (hg : SlopeBoundOn g K2 s) :
    SlopeBoundOn (fun z => f z + g z) (K1 + K2) s := fun z hz w hw => by
  have e : f z + g z - (f w + g w) = (f z - f w) + (g z - g w) := by abel
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf z hz w hw) (hg z hz w hw))

/-- A slope bound passes to a function that agrees on the set: if `g` has slope at most `K` on `s`
and `f = g` on `s`, then `f` has slope at most `K` on `s`. -/
theorem SlopeBoundOn.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Space → E}
    {K : ℝ} {s : Set Space} (h : SlopeBoundOn g K s) (he : ∀ z ∈ s, f z = g z) :
    SlopeBoundOn f K s := fun z hz w hw => by
  rw [he z hz, he w hw]
  exact h z hz w hw

/-- The product rule for slope bounds. Let `B` be a continuous bilinear map with
`‖B u v‖ ≤ ‖u‖ * ‖v‖`. If on `s` the function `f` has slope at most `K1` and norm at most `M1`,
and `g` has slope at most `K2` and norm at most `M2`, then `z ↦ B (f z) (g z)` has slope at most
`K1 * M2 + M1 * K2` on `s`. -/
theorem SlopeBoundOn.bilin {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (hB : ∀ u v, ‖B u v‖ ≤ ‖u‖ * ‖v‖) {f : Space → E} {g : Space → F}
    {K1 K2 M1 M2 : ℝ} {s : Set Space} (hf : SlopeBoundOn f K1 s) (hg : SlopeBoundOn g K2 s)
    (hf0 : ∀ z ∈ s, ‖f z‖ ≤ M1) (hg0 : ∀ z ∈ s, ‖g z‖ ≤ M2) :
    SlopeBoundOn (fun z => B (f z) (g z)) (K1 * M2 + M1 * K2) s := fun z hz w hw => by
  have e : B (f z) (g z) - B (f w) (g w) = B (f z - f w) (g z) + B (f w) (g z - g w) := by
    simp only [map_sub, sub_apply]
    abel
  rw [e]
  have h1 := hf z hz w hw
  have h2 := hg z hz w hw
  have n1 := hg0 z hz
  have n2 := hf0 w hw
  calc ‖B (f z - f w) (g z) + B (f w) (g z - g w)‖ ≤ ‖f z - f w‖ * ‖g z‖ + ‖f w‖ * ‖g z - g w‖ :=
        (norm_add_le _ _).trans (add_le_add (hB _ _) (hB _ _))
    _ ≤ (K1 * ‖z - w‖) * M2 + M1 * (K2 * ‖z - w‖) :=
        add_le_add (mul_le_mul h1 n1 (norm_nonneg _) ((norm_nonneg _).trans h1))
          (mul_le_mul n2 h2 (norm_nonneg _) ((norm_nonneg _).trans n2))
    _ = (K1 * M2 + M1 * K2) * ‖z - w‖ := by ring

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- The field `v` divided by `1 + ‖y‖`: `scaledField v σ y = (1 + ‖y‖)⁻¹ • v σ y`. -/
def scaledField (v : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space := (1 + ‖y‖)⁻¹ • v σ y

/-- The field `v` divided by `√(1 + ‖y‖²)`: `dampedField v σ y = (√(1 + ‖y‖ ^ 2))⁻¹ • v σ y`. -/
def dampedField (v : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • v σ y

end

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- The part of the field `F` in the closed ball of radius `R` about `0`: `ballPart R F σ y = F σ y`
for `‖y‖ ≤ R` and `0` otherwise. -/
def ballPart (R : ℝ) (F : ℝ → Space → Space) : ℝ → Space → Space :=
  fun σ y => (Metric.closedBall (0 : Space) R).indicator (F σ) y

open MeasureTheory Set Real in
open scoped ContDiff in
/-- The tensor product of two vector fields on `ℝ³`: `tensorField a b z j k = a z j * b z k`. -/
def tensorField (a b : Space → Space) : Space → Fin 3 → Fin 3 → ℝ := fun z j k => a z j * b z k

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal in
/-- The closed annulus `{ξ | 1 / (n + 1) ≤ ‖ξ‖ ≤ n + 1}` of `ℝ³`. -/
def annulus (n : ℕ) : Set Space := {ξ | ((n : ℝ) + 1)⁻¹ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (n : ℝ) + 1}

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open Filter in
open scoped ContDiff Topology in
/-- If `f` is differentiable on the ball of radius `r` about `y` with `‖Df‖ ≤ K` there, then `f` has
slope at most `K` on that ball: `‖f z - f w‖ ≤ K ‖z - w‖`. -/
theorem slopeBoundOn_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E} {y : Space} {r K : ℝ}
    (hd : ∀ z ∈ Metric.ball y r, DifferentiableAt ℝ f z) (hb : ∀ z ∈ Metric.ball y r, ‖fderiv ℝ f z‖ ≤ K) :
    SlopeBoundOn f K (Metric.ball y r) := fun _z hz _w hw =>
  (convex_ball y r).norm_image_sub_le_of_norm_fderiv_le hd hb hw hz

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- `‖dampedField v σ y‖² = ‖v σ y‖² / (1 + ‖y‖²)`. -/
theorem norm_dampedField_sq (v : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    ‖dampedField v σ y‖ ^ 2 = ‖v σ y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  unfold dampedField
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le, div_eq_inv_mul]

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal in
/-- The closed annulus `annulus n` of `ℝ³` is a measurable set. -/
theorem measurableSet_annulus (n : ℕ) : MeasurableSet (annulus n) :=
  ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet

end Breakdown
