/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.ZetaValues

/-!
# Bernstein's inequality for trigonometric sums

## Motivation

How large can the derivative of a trigonometric polynomial of degree `n` be, compared with the
polynomial itself? Bernstein's answer is `‖T'‖∞ ≤ n ‖T‖∞`, and the constant `n` is sharp.

## The idea

We prove the inequality for finite sums of `cos (ω x) a` and `sin (ω x) b` with real frequencies
`|ω| ≤ σ` and coefficients in a normed space, with the constant `σ`. For integer frequencies this
is the classical statement.

The proof is an interpolation formula of M. Riesz, in the form that Boas gave it. For `σ > 0`
and every such sum `T`,

`T'(x) = ∑ⱼ cⱼ (T(x + yⱼ) - T(x - yⱼ))`, with `cⱼ = (4σ/π²) (-1)ʲ/(2j+1)²` and
`yⱼ = (2j+1) π/(2σ)`.

It is enough to check the formula on `cos (ω x)` and `sin (ω x)`, where it says that
`∑ⱼ (-1)ʲ sin((2j+1) φ)/(2j+1)² = π φ/4` for `|φ| ≤ π/2`. This is the Fourier series of the
triangle wave, and it follows from Mathlib's series of the Bernoulli polynomial `B₂`. Taking
norms in the formula gives `‖T'(x)‖ ≤ 2 ‖T‖∞ ∑ⱼ |cⱼ|`, and `∑ⱼ |cⱼ| = σ/2` because
`∑ⱼ 1/(2j+1)² = π²/8`.

## Main results

All of them hold for every normed space `E`, every `σ ≥ 0` and every sum in `trigSums σ E`.

* `trigSums σ E`: the finite trigonometric sums with frequencies of absolute value at most `σ`.
* `hasSum_cos_odd_div_sq`, `hasSum_sin_odd_div_sq` (all `θ ∈ [0,π]`, all `|φ| ≤ π/2`): the two
  series.
* `hasSum_deriv_of_mem_trigSums` (all `σ > 0`): the interpolation formula for the derivative.
* `norm_deriv_le_of_mem_trigSums`: Bernstein's inequality `‖T'(x)‖ ≤ σ C` when `‖T‖ ≤ C` on `ℝ`.
* `norm_iteratedDeriv_le_of_mem_trigSums`: `‖T⁽ᵏ⁾(x)‖ ≤ σᵏ C` for every order `k`.

## Relations

`deriv_mem_trigSums` and `iteratedDeriv_mem_trigSums` say that derivatives stay in `trigSums σ E`,
which is how the first-order inequality gives every order. `TrigPoly2Moments` of this library
bounds derivatives of a table by moments of its coefficients; Bernstein's inequality bounds them
by the size of the function, which is what (7.2) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 67) uses. `Approximation.BilinearInterpolation` has their (7.1).

## What stays open

The frequencies are real, so the sums need not be periodic, and the bound `C` is asked on all of
`ℝ`. For a periodic sum a bound on one period is a bound on `ℝ`; that reduction, and the reduction
to a quarter period under reflection symmetries, are not in this module. Sharpness of the
constant (`T = sin (σ x)`) is not stated.

## References

* S. N. Bernstein, "Sur l'ordre de la meilleure approximation des fonctions continues par des
  polynômes de degré donné", *Mémoires de l'Académie Royale de Belgique* (2) 4 (1912), 1-103.
* M. Riesz, "Eine trigonometrische Interpolationsformel und einige Ungleichungen für Polynome",
  *Jahresbericht der Deutschen Mathematiker-Vereinigung* 23 (1914), 354-368.
* R. P. Boas, *Entire Functions*, Academic Press, New York, 1954. Section 11.1: the
  interpolation formula for functions of exponential type and Bernstein's inequality.
-/

@[expose] public section

open Real Set

namespace PDE.Analysis

/-! ### Two Fourier series -/

/-- The Bernoulli polynomial of degree two is `x² - x + 1/6`. -/
private theorem bernoulli_two_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x ^ 2 - x + 1 / 6 := by
  rw [Polynomial.eval_map, Polynomial.bernoulli]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval₂_add,
    Polynomial.eval₂_monomial]
  rw [bernoulli_zero, bernoulli_one, bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1),
    bernoulli'_two]
  norm_num
  ring

/-- **The cosine series of the odd harmonics.** For `0 ≤ θ ≤ π`,
`∑ⱼ cos((2j+1) θ)/(2j+1)² = π²/8 - π θ/4`. It is the series of `B₂` over all harmonics minus
its even part, which is a quarter of the same series at `2θ`. -/
theorem hasSum_cos_odd_div_sq {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    HasSum (fun j : ℕ ↦ cos ((2 * j + 1) * θ) / (2 * j + 1) ^ 2) (π ^ 2 / 8 - π * θ / 4) := by
  have hpi : (0 : ℝ) < π := pi_pos
  set x : ℝ := θ / (2 * π) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ (by positivity)]; linarith
  let f : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 2 * cos (2 * π * n * x)
  have hc : (-1 : ℝ) ^ (1 + 1) * (2 * π) ^ 2 / 2 / ((Nat.factorial 2 : ℕ) : ℝ) = π ^ 2 := by
    norm_num [Nat.factorial]
    ring
  have hfull : HasSum f (π ^ 2 * (x ^ 2 - x + 1 / 6)) := by
    have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero (x := x) ⟨hx0, by linarith⟩
    simp only [Nat.mul_one, bernoulli_two_eval] at h
    rwa [hc] at h
  have heven : HasSum (fun k : ℕ ↦ f (2 * k))
      (1 / 4 * (π ^ 2 * ((2 * x) ^ 2 - 2 * x + 1 / 6))) := by
    have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero (x := 2 * x)
      ⟨by positivity, by linarith⟩
    simp only [Nat.mul_one, bernoulli_two_eval] at h
    rw [hc] at h
    convert h.mul_left (1 / 4) using 2 with k
    simp only [f]
    push_cast
    rw [show 2 * π * (2 * (k : ℝ)) * x = 2 * π * k * (2 * x) by ring, mul_pow]
    ring
  have hodd : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hfull.summable.comp_injective fun a b h ↦ by simpa using h
  have hval := (heven.even_add_odd hodd.hasSum).unique hfull
  have hsum : ∑' k : ℕ, f (2 * k + 1) = π ^ 2 / 8 - π * θ / 4 := by
    have hθ : θ = 2 * π * x := by rw [hx]; field_simp
    rw [hθ]
    linear_combination hval
  rw [← hsum]
  convert hodd.hasSum using 2 with j
  simp only [f]
  push_cast
  rw [show 2 * π * (2 * (j : ℝ) + 1) * x = (2 * j + 1) * θ by rw [hx]; field_simp]
  ring

/-- **The sine series of the triangle wave.** For `|φ| ≤ π/2`,
`∑ⱼ (-1)ʲ sin((2j+1) φ)/(2j+1)² = π φ/4`. This is `hasSum_cos_odd_div_sq` at `θ = π/2 - φ`. -/
theorem hasSum_sin_odd_div_sq {φ : ℝ} (hφ : |φ| ≤ π / 2) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * sin ((2 * j + 1) * φ) / (2 * j + 1) ^ 2) (π * φ / 4) := by
  have hφ' := abs_le.mp hφ
  have h := hasSum_cos_odd_div_sq (θ := π / 2 - φ) (by linarith) (by linarith)
  convert h using 2 with j
  · rw [show (2 * (j : ℝ) + 1) * (π / 2 - φ) = j * π + (π / 2 - (2 * j + 1) * φ) by ring,
      cos_add, cos_nat_mul_pi, sin_nat_mul_pi, cos_pi_div_two_sub, zero_mul, sub_zero]
  · ring

/-- `∑ⱼ 1/(2j+1)² = π²/8`. -/
theorem hasSum_one_div_odd_sq : HasSum (fun j : ℕ ↦ 1 / (2 * (j : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  have h := hasSum_cos_odd_div_sq (θ := 0) le_rfl pi_pos.le
  simpa using h

/-! ### Trigonometric sums -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite trigonometric sums with real frequencies of absolute value at most `σ` and values
in `E`: the real span of the functions `x ↦ cos (ω x) • a` and `x ↦ sin (ω x) • a` with
`|ω| ≤ σ`. For integer frequencies these are the trigonometric polynomials of degree at most
`σ` with coefficients in `E`. -/
def trigSums (σ : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (ℝ → E) :=
  Submodule.span ℝ {T | (∃ (ω : ℝ) (a : E), |ω| ≤ σ ∧ T = fun x ↦ cos (ω * x) • a) ∨
    ∃ (ω : ℝ) (a : E), |ω| ≤ σ ∧ T = fun x ↦ sin (ω * x) • a}

/-- `x ↦ cos (ω x) • a` is a trigonometric sum of frequency at most `σ` when `|ω| ≤ σ`. -/
theorem cos_smul_mem_trigSums {σ ω : ℝ} (h : |ω| ≤ σ) (a : E) :
    (fun x ↦ cos (ω * x) • a) ∈ trigSums σ E :=
  Submodule.subset_span (Or.inl ⟨ω, a, h, rfl⟩)

/-- `x ↦ sin (ω x) • a` is a trigonometric sum of frequency at most `σ` when `|ω| ≤ σ`. -/
theorem sin_smul_mem_trigSums {σ ω : ℝ} (h : |ω| ≤ σ) (a : E) :
    (fun x ↦ sin (ω * x) • a) ∈ trigSums σ E :=
  Submodule.subset_span (Or.inr ⟨ω, a, h, rfl⟩)

/-- A constant is a trigonometric sum of every frequency bound `σ ≥ 0`. -/
theorem const_mem_trigSums {σ : ℝ} (hσ : 0 ≤ σ) (a : E) : (fun _ ↦ a) ∈ trigSums σ E := by
  have h := cos_smul_mem_trigSums (σ := σ) (ω := 0) (by simpa using hσ) a
  simpa using h

/-- A larger frequency bound allows more sums. -/
theorem trigSums_mono {σ τ : ℝ} (h : σ ≤ τ) : trigSums σ E ≤ trigSums τ E := by
  refine Submodule.span_mono ?_
  rintro T (⟨ω, a, hω, rfl⟩ | ⟨ω, a, hω, rfl⟩)
  · exact Or.inl ⟨ω, a, hω.trans h, rfl⟩
  · exact Or.inr ⟨ω, a, hω.trans h, rfl⟩

/-- An induction principle for trigonometric sums: a property of functions that holds for the
generators `cos (ω x) • a` and `sin (ω x) • a` with `|ω| ≤ σ`, for zero, for sums and for real
multiples holds for every sum in `trigSums σ E`. -/
theorem trigSums_induction {σ : ℝ} {p : (ℝ → E) → Prop}
    (hcos : ∀ (ω : ℝ) (a : E), |ω| ≤ σ → p fun x ↦ cos (ω * x) • a)
    (hsin : ∀ (ω : ℝ) (a : E), |ω| ≤ σ → p fun x ↦ sin (ω * x) • a)
    (hzero : p 0) (hadd : ∀ T S, p T → p S → p (T + S)) (hsmul : ∀ (r : ℝ) T, p T → p (r • T))
    {T : ℝ → E} (hT : T ∈ trigSums σ E) : p T := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    rcases hT with ⟨ω, a, hω, rfl⟩ | ⟨ω, a, hω, rfl⟩
    · exact hcos ω a hω
    · exact hsin ω a hω
  | zero => exact hzero
  | add T S _ _ hT hS => exact hadd T S hT hS
  | smul r T _ hT => exact hsmul r T hT

/-- A trigonometric sum is differentiable. -/
theorem differentiable_of_mem_trigSums {σ : ℝ} {T : ℝ → E} (hT : T ∈ trigSums σ E) :
    Differentiable ℝ T := by
  refine trigSums_induction (p := fun T ↦ Differentiable ℝ T) (fun ω a _ ↦ ?_) (fun ω a _ ↦ ?_)
    (differentiable_const 0) (fun T S hT hS ↦ hT.add hS) (fun r T hT ↦ hT.const_smul r) hT
  · exact (differentiable_cos.comp (differentiable_id.const_mul ω)).smul_const a
  · exact (differentiable_sin.comp (differentiable_id.const_mul ω)).smul_const a

/-- A trigonometric sum is smooth of every order. -/
theorem contDiff_of_mem_trigSums {σ : ℝ} {T : ℝ → E} (hT : T ∈ trigSums σ E)
    {n : WithTop ℕ∞} : ContDiff ℝ n T := by
  refine trigSums_induction (p := fun T ↦ ContDiff ℝ n T) (fun ω a _ ↦ ?_) (fun ω a _ ↦ ?_)
    contDiff_const (fun T S hT hS ↦ hT.add hS) (fun r T hT ↦ hT.const_smul r) hT
  · exact (contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const
  · exact (contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const

/-- The derivative of a trigonometric sum is a trigonometric sum with the same frequency
bound. -/
theorem deriv_mem_trigSums {σ : ℝ} {T : ℝ → E} (hT : T ∈ trigSums σ E) :
    deriv T ∈ trigSums σ E := by
  refine trigSums_induction (p := fun T ↦ Differentiable ℝ T ∧ deriv T ∈ trigSums σ E)
    (fun ω a hω ↦ ⟨?_, ?_⟩) (fun ω a hω ↦ ⟨?_, ?_⟩) ⟨differentiable_const 0, ?_⟩
    (fun T S hT hS ↦ ⟨hT.1.add hS.1, ?_⟩) (fun r T hT ↦ ⟨hT.1.const_smul r, ?_⟩) hT |>.2
  · exact (differentiable_cos.comp (differentiable_id.const_mul ω)).smul_const a
  · have hd : deriv (fun x ↦ cos (ω * x) • a) = fun x ↦ sin (ω * x) • (-ω • a) := by
      funext x
      have h := (((hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).smul_const
        a).deriv
      simp only [Function.comp_def] at h
      rw [h, smul_smul]
      ring_nf
    rw [hd]
    exact sin_smul_mem_trigSums hω _
  · exact (differentiable_sin.comp (differentiable_id.const_mul ω)).smul_const a
  · have hd : deriv (fun x ↦ sin (ω * x) • a) = fun x ↦ cos (ω * x) • (ω • a) := by
      funext x
      have h := (((hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).smul_const
        a).deriv
      simp only [Function.comp_def] at h
      rw [h, smul_smul]
      ring_nf
    rw [hd]
    exact cos_smul_mem_trigSums hω _
  · rw [show deriv (0 : ℝ → E) = 0 from funext fun x ↦ deriv_const x 0]
    exact Submodule.zero_mem _
  · rw [show deriv (T + S) = deriv T + deriv S from funext fun x ↦ deriv_add (hT.1 x) (hS.1 x)]
    exact Submodule.add_mem _ hT.2 hS.2
  · rw [show deriv (r • T) = r • deriv T from funext fun x ↦ deriv_const_smul r (hT.1 x)]
    exact Submodule.smul_mem _ r hT.2

/-- Every derivative of a trigonometric sum is a trigonometric sum with the same frequency
bound. -/
theorem iteratedDeriv_mem_trigSums {σ : ℝ} {T : ℝ → E} (hT : T ∈ trigSums σ E) (k : ℕ) :
    iteratedDeriv k T ∈ trigSums σ E := by
  induction k with
  | zero => simpa using hT
  | succ k ih => rw [iteratedDeriv_succ]; exact deriv_mem_trigSums ih

/-! ### The interpolation formula and Bernstein's inequality -/

/-- The weight `(4σ/π²) (-1)ʲ/(2j+1)²` of the interpolation formula. -/
noncomputable def rieszWeight (σ : ℝ) (j : ℕ) : ℝ := 4 * σ / π ^ 2 * ((-1) ^ j / (2 * j + 1) ^ 2)

/-- The shift `(2j+1) π/(2σ)` of the interpolation formula. -/
noncomputable def rieszShift (σ : ℝ) (j : ℕ) : ℝ := (2 * j + 1) * π / (2 * σ)

/-- **The interpolation formula of M. Riesz and Boas.** For `σ > 0` and a trigonometric sum `T`
with frequencies of absolute value at most `σ`,
`T'(x) = ∑ⱼ cⱼ (T(x + yⱼ) - T(x - yⱼ))` with `cⱼ = rieszWeight σ j` and `yⱼ = rieszShift σ j`.
The formula is linear in `T`, and on `cos (ω x)` and `sin (ω x)` it is the sine series of the
triangle wave at `φ = π ω/(2σ)`. -/
theorem hasSum_deriv_of_mem_trigSums {σ : ℝ} (hσ : 0 < σ) {T : ℝ → E} (hT : T ∈ trigSums σ E)
    (x : ℝ) :
    HasSum (fun j : ℕ ↦ rieszWeight σ j • (T (x + rieszShift σ j) - T (x - rieszShift σ j)))
      (deriv T x) := by
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  have hσ0 : σ ≠ 0 := hσ.ne'
  -- The series of the triangle wave at `φ = π ω/(2σ)`, scaled.
  have hseries : ∀ ω : ℝ, |ω| ≤ σ → ∀ K : ℝ,
      HasSum (fun j : ℕ ↦ rieszWeight σ j * (K * sin (ω * rieszShift σ j))) (K * ω / 2) := by
    intro ω hω K
    have hφ : |π * ω / (2 * σ)| ≤ π / 2 := by
      rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * σ),
        div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
    convert (hasSum_sin_odd_div_sq hφ).mul_left (4 * σ / π ^ 2 * K) using 2 with j
    · rw [rieszWeight, rieszShift,
        show ω * ((2 * (j : ℝ) + 1) * π / (2 * σ)) = (2 * j + 1) * (π * ω / (2 * σ)) by ring]
      ring
    · field_simp
  refine trigSums_induction (p := fun T ↦ Differentiable ℝ T ∧ HasSum (fun j : ℕ ↦
      rieszWeight σ j • (T (x + rieszShift σ j) - T (x - rieszShift σ j))) (deriv T x))
    (fun ω a hω ↦ ⟨(differentiable_cos.comp (differentiable_id.const_mul ω)).smul_const a, ?_⟩)
    (fun ω a hω ↦ ⟨(differentiable_sin.comp (differentiable_id.const_mul ω)).smul_const a, ?_⟩)
    ⟨differentiable_const 0, ?_⟩ (fun T S hT hS ↦ ⟨hT.1.add hS.1, ?_⟩)
    (fun r T hT ↦ ⟨hT.1.const_smul r, ?_⟩) hT |>.2
  · -- `T = cos (ω x) • a`
    have hd : deriv (fun x ↦ cos (ω * x) • a) x = (-2 * sin (ω * x) * ω / 2) • a := by
      have h := (((hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).smul_const
        a).deriv
      simp only [Function.comp_def] at h
      rw [h]
      ring_nf
    rw [hd]
    convert (hseries ω hω (-2 * sin (ω * x))).smul_const a using 2 with j
    rw [← sub_smul, smul_smul, mul_add ω, mul_sub ω, cos_add, cos_sub]
    congr 1
    ring
  · -- `T = sin (ω x) • a`
    have hd : deriv (fun x ↦ sin (ω * x) • a) x = (2 * cos (ω * x) * ω / 2) • a := by
      have h := (((hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).smul_const
        a).deriv
      simp only [Function.comp_def] at h
      rw [h]
      ring_nf
    rw [hd]
    convert (hseries ω hω (2 * cos (ω * x))).smul_const a using 2 with j
    rw [← sub_smul, smul_smul, mul_add ω, mul_sub ω, sin_add, sin_sub]
    congr 1
    ring
  · simp
  · -- sums
    rw [deriv_add (hT.1 x) (hS.1 x)]
    convert hT.2.add hS.2 using 2 with j
    simp only [Pi.add_apply]
    rw [← smul_add]
    congr 1
    abel
  · -- real multiples
    rw [deriv_const_smul r (hT.1 x)]
    convert hT.2.const_smul r using 2 with j
    simp only [Pi.smul_apply]
    rw [← smul_sub, smul_comm]

/-- The absolute value of the weight of the interpolation formula, for `σ > 0`. -/
theorem abs_rieszWeight {σ : ℝ} (hσ : 0 < σ) (j : ℕ) :
    |rieszWeight σ j| = 4 * σ / π ^ 2 * (1 / (2 * (j : ℝ) + 1) ^ 2) := by
  rw [rieszWeight, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * σ / π ^ 2), abs_div,
    abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * (j : ℝ) + 1) ^ 2)]

/-- **Bernstein's inequality.** Let `T` be a finite sum of `cos (ω x) a` and `sin (ω x) b` with
real frequencies `|ω| ≤ σ` and coefficients in a normed space, and let `‖T‖ ≤ C` on `ℝ`. Then
`‖T'(x)‖ ≤ σ C` at every `x`. For a trigonometric polynomial of degree `n` this is
`‖T'‖∞ ≤ n ‖T‖∞`, with the sharp constant. The interpolation formula writes `T'(x)` as a series
of differences of values of `T` with weights of total size `σ/2`. -/
theorem norm_deriv_le_of_mem_trigSums {σ C : ℝ} {T : ℝ → E} (hσ : 0 ≤ σ)
    (hT : T ∈ trigSums σ E) (hC : ∀ y, ‖T y‖ ≤ C) (x : ℝ) : ‖deriv T x‖ ≤ σ * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- For a positive frequency bound, take norms in the interpolation formula.
  have hpos : ∀ τ : ℝ, 0 < τ → T ∈ trigSums τ E → ‖deriv T x‖ ≤ τ * C := by
    intro τ hτ hTτ
    have hbound : HasSum (fun j : ℕ ↦ 4 * τ / π ^ 2 * (2 * C) * (1 / (2 * (j : ℝ) + 1) ^ 2))
        (4 * τ / π ^ 2 * (2 * C) * (π ^ 2 / 8)) := hasSum_one_div_odd_sq.mul_left _
    refine ((hasSum_deriv_of_mem_trigSums hτ hTτ x).norm_le_of_bounded hbound fun j ↦ ?_).trans_eq
      (by field_simp; ring)
    rw [norm_smul, Real.norm_eq_abs, abs_rieszWeight hτ]
    have hdiff : ‖T (x + rieszShift τ j) - T (x - rieszShift τ j)‖ ≤ 2 * C :=
      (norm_sub_le _ _).trans (by linarith [hC (x + rieszShift τ j), hC (x - rieszShift τ j)])
    calc 4 * τ / π ^ 2 * (1 / (2 * (j : ℝ) + 1) ^ 2) *
          ‖T (x + rieszShift τ j) - T (x - rieszShift τ j)‖
        ≤ 4 * τ / π ^ 2 * (1 / (2 * (j : ℝ) + 1) ^ 2) * (2 * C) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by ring
  -- The frequency bound `σ` is the limit of the bounds `σ + δ`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / (C + 1) := by positivity
  have h := hpos (σ + ε / (C + 1)) (by linarith) (trigSums_mono (by linarith) hT)
  have hle : ε / (C + 1) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Bernstein's inequality for every order.** With the hypotheses of
`norm_deriv_le_of_mem_trigSums`, `‖T⁽ᵏ⁾(x)‖ ≤ σᵏ C` for every `k`: the derivatives stay in
`trigSums σ E`, so the first-order inequality applies `k` times. -/
theorem norm_iteratedDeriv_le_of_mem_trigSums {σ C : ℝ} {T : ℝ → E} (hσ : 0 ≤ σ)
    (hT : T ∈ trigSums σ E) (hC : ∀ y, ‖T y‖ ≤ C) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k T x‖ ≤ σ ^ k * C := by
  induction k generalizing x with
  | zero => simpa using hC x
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (norm_deriv_le_of_mem_trigSums hσ (iteratedDeriv_mem_trigSums hT k) ih x).trans_eq
      (by ring)

end PDE.Analysis
