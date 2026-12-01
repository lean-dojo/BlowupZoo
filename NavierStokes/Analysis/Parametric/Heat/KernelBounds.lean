/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod
public import NavierStokes.Analysis.Flat.KernelBounds
import Core.Calculus.IteratedDeriv
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Joint parameter derivatives of the normalized flat kernel

Lemma A.9 of the paper bounds the flat primitive kernel after the substitution
`x ↦ x / √(1 + x² t)`, one variable at a time. The heat constructions also need these bounds jointly
in an extra parameter `y` from an arbitrary normed space, since the profile `b` there depends on
both.

For `kernel c j b (y, x) t = ½ e^{-ct} (1 + x² t)^{(j-3)/2} b(y, x/√(1 + x² t))`, every total
Fréchet derivative in `(y, x)` on a ball of radius `R` is bounded by `C (1 + t)^N e^{-ct}`, given
bounds on finitely many jets of `b` on the same ball. The proof composes the one-variable bounds of
`FlatKernelBounds` with generic estimates for pairs, linear maps and products, and a lemma that
combines finitely many polynomial majorants into one. The parameter space need not be
finite-dimensional.

## Main definitions

* `rawKernel`, `kernel`: the kernel without and with its exponential factor.

## Main results

* `finite_polynomial_majorant`: finitely many polynomial bounds combine into one.
* `rawKernel_iteratedFDeriv_bound`: the joint derivatives of the raw kernel grow polynomially.
* `kernel_iteratedFDeriv_bound_of_jetBounds`: the joint derivatives of the kernel are bounded by
  `C (1 + t)^N e^{-ct}`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma A.9: the bound of the integrand of `B` by `e^{-cv}` times a polynomial in `v`,
  jointly in an extra parameter.
-/

public section

noncomputable section

open Set
open scoped ContDiff BigOperators

namespace NavierStokes.ParametricKernelBounds

open FlatKernelBounds

/-- Combine finitely many polynomial bounds, allowing distinct initial constants and degrees. -/
private theorem finite_polynomial_majorant {X : Type*} [NormedAddCommGroup X]
    (f : ℕ → X → ℝ → ℝ) (R : ℝ) (n : ℕ) :
    (∀ k ≤ n, ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ y t,
      ‖y‖ ≤ R → 0 ≤ t → f k y t ≤ C * (1 + t) ^ N) →
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ k ≤ n, ∀ y t,
      ‖y‖ ≤ R → 0 ≤ t → f k y t ≤ C * (1 + t) ^ N := by
  induction n with
  | zero =>
      intro h
      obtain ⟨C, N, hC, hb⟩ := h 0 le_rfl
      exact ⟨C, N, hC, fun k hk ↦ by obtain rfl := Nat.le_zero.mp hk; exact hb⟩
  | succ n ih =>
      intro h
      obtain ⟨C, N, hC, hb⟩ := ih (fun k hk ↦ h k (hk.trans (Nat.le_succ n)))
      obtain ⟨D, M, hD, hd⟩ := h (n + 1) le_rfl
      refine ⟨C + D, N + M, add_nonneg hC hD, fun k hk y t hy ht ↦ ?_⟩
      have ht1 : 1 ≤ 1 + t := by linarith
      rcases lt_or_eq_of_le hk with hlt | rfl
      · calc
          f k y t ≤ C * (1 + t) ^ N := hb k (Nat.le_of_lt_succ hlt) y t hy ht
          _ ≤ (C + D) * (1 + t) ^ (N + M) := by
            gcongr
            exacts [le_add_of_nonneg_right hD, Nat.le_add_right N M]
      · calc
          f (n + 1) y t ≤ D * (1 + t) ^ M := hd y t hy ht
          _ ≤ (C + D) * (1 + t) ^ (N + M) := by
            gcongr
            exacts [le_add_of_nonneg_left hC, Nat.le_add_left M N]

section General

variable {X F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivatives of a pair are bounded by the sum of the derivatives of its components. -/
private theorem norm_iteratedFDeriv_pair_le {f : X → F} {g : X → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (f y, g y)) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt (Core.natCast_le_infty n),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

/-- Every derivative of positive order of a continuous linear map is bounded by its norm. -/
theorem norm_iteratedFDeriv_linear_le (L : X →L[ℝ] F) (n : ℕ) (hn : 1 ≤ n) (x : X) :
    ‖iteratedFDeriv ℝ n L x‖ ≤ ‖L‖ := by
  cases n with
  | zero => simp at hn
  | succ n =>
      rw [← norm_iteratedFDeriv_fderiv]
      rw [show fderiv ℝ (L : X → F) = fun _ ↦ L by
        funext y
        exact L.fderiv]
      cases n with
      | zero => simp
      | succ n => simp [iteratedFDeriv_succ_const]

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function of the second coordinate alone has derivatives bounded by its one-variable
derivatives. -/
private theorem norm_iteratedFDeriv_scalar_snd_le {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (y : E × ℝ) :
    ‖iteratedFDeriv ℝ n (fun z : E × ℝ ↦ f z.2) y‖ ≤
      |iteratedDeriv n f y.2| := by
  have heq := (ContinuousLinearMap.snd ℝ E ℝ).iteratedFDeriv_comp_right
    hf y (Core.natCast_le_infty n)
  change ‖iteratedFDeriv ℝ n (f ∘ (ContinuousLinearMap.snd ℝ E ℝ)) y‖ ≤ _
  rw [heq]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
    (by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs])

/-- The substituted coordinate `x / √(1 + x² t)` as a kernel expression. -/
def coordinateExpr : Expr := .mul .x .invRoot

/-- The substituted coordinate agrees with the evaluation of its expression. -/
private theorem coordinate_eq_expr (x t : ℝ) :
    coordinate x t = coordinateExpr.eval (fun _ ↦ 0) x t := by rfl

/-- The substituted coordinate is smooth in `x` for `t ≥ 0`. -/
private theorem coordinate_contDiff {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x ↦ coordinate x t) := by
  simp_rw [coordinate_eq_expr]
  exact coordinateExpr.contDiff_eval contDiff_const ht

/-- The `x`-derivatives of the substituted coordinate have polynomial growth in `t`, uniformly on
`|x| ≤ R`. -/
private theorem coordinate_derivative_bound (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x t : ℝ, |x| ≤ R → 0 ≤ t →
      |iteratedDeriv n (fun y ↦ coordinate y t) x| ≤ C * (1 + t) ^ N := by
  obtain ⟨C, N, hC, hbound⟩ :=
    ((Expr.diff^[n]) coordinateExpr).polynomialBound (b := fun _ ↦ 0) contDiff_const hR
  refine ⟨C, N, hC, fun x t hx ht ↦ ?_⟩
  simp_rw [coordinate_eq_expr]
  rw [coordinateExpr.iteratedDeriv_eval contDiff_const ht n]
  exact hbound x t hx ht

/-- The substitution `(y, x) ↦ (y, x / √(1 + x² t))`. -/
def transform (t : ℝ) (y : E × ℝ) : E × ℝ := (y.1, coordinate y.2 t)

/-- The substitution is smooth for `t ≥ 0`. -/
private theorem transform_contDiff {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (transform (E := E) t) :=
  contDiff_fst.prodMk ((coordinate_contDiff ht).comp contDiff_snd)

omit [NormedSpace ℝ E] in
/-- The substitution does not increase norms. -/
private theorem norm_transform_le {t : ℝ} (ht : 0 ≤ t) (y : E × ℝ) :
    ‖transform t y‖ ≤ ‖y‖ := by
  simp only [transform, Prod.norm_def, Real.norm_eq_abs]
  exact max_le_max_left _ (abs_coordinate_le ht)

/-- The derivatives of the substitution have polynomial growth in `t` on the ball of radius `R`. -/
private theorem transform_derivative_bound (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ y : E × ℝ, ∀ t : ℝ,
      ‖y‖ ≤ R → 0 ≤ t →
      ‖iteratedFDeriv ℝ n (transform t) y‖ ≤ C * (1 + t) ^ N := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨R, 0, hR, fun y t hy ht ↦ ?_⟩
    simpa using (norm_transform_le ht y).trans hy
  · obtain ⟨C, N, hC, hbound⟩ := coordinate_derivative_bound n hR
    refine ⟨C + 1, N, by positivity, fun y t hy ht ↦ ?_⟩
    have hcoord : |y.2| ≤ R := by
      simpa only [Real.norm_eq_abs] using (norm_snd_le y).trans hy
    have hpow : 1 ≤ (1 + t) ^ N := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 1 + t) (Nat.zero_le N)
    calc
      ‖iteratedFDeriv ℝ n (transform t) y‖ ≤
        ‖iteratedFDeriv ℝ n (ContinuousLinearMap.fst ℝ E ℝ) y‖ +
          ‖iteratedFDeriv ℝ n (fun z : E × ℝ ↦ coordinate z.2 t) y‖ :=
          norm_iteratedFDeriv_pair_le contDiff_fst ((coordinate_contDiff ht).comp contDiff_snd) n y
      _ ≤ 1 + |iteratedDeriv n (fun x ↦ coordinate x t) y.2| := add_le_add
          ((norm_iteratedFDeriv_linear_le _ n hn y).trans (ContinuousLinearMap.norm_fst_le ℝ E ℝ))
          (norm_iteratedFDeriv_scalar_snd_le (coordinate_contDiff ht) n y)
      _ ≤ 1 + C * (1 + t) ^ N := add_le_add_right (hbound y.2 t hcoord ht) 1
      _ ≤ (C + 1) * (1 + t) ^ N := by nlinarith

/-- The amplitude `(1 + x² t)^{(j-3)/2}`, written with powers of the square root. -/
def amplitude (j : ℕ) (x t : ℝ) : ℝ := denominator x t ^ j / denominator x t ^ 3

/-- The amplitude is smooth in `x` for `t ≥ 0`. -/
theorem amplitude_contDiff (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x ↦ amplitude j x t) := by
  have heq : (fun x ↦ amplitude j x t) = fun x ↦ (kernelExpr j).eval (fun _ ↦ 1) x t := by
    funext x
    simp [amplitude, kernelExpr, Expr.eval, div_eq_mul_inv, inv_pow]
  rw [heq]
  exact (kernelExpr j).contDiff_eval contDiff_const ht

/-- The joint derivatives of the amplitude, as a function of `(y, x)`, have polynomial growth in
`t`. -/
private theorem amplitude_joint_derivative_bound (j n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ y : E × ℝ, ∀ t : ℝ,
      ‖y‖ ≤ R → 0 ≤ t →
      ‖iteratedFDeriv ℝ n (fun z : E × ℝ ↦ amplitude j z.2 t) y‖ ≤
        C * (1 + t) ^ N := by
  obtain ⟨C, N, hC, hbound⟩ : ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x t : ℝ, |x| ≤ R → 0 ≤ t →
      |iteratedDeriv n (fun y ↦ amplitude j y t) x| ≤ C * (1 + t) ^ N := by
    simpa only [amplitude, mul_one] using
      (unweighted_iteratedDeriv_bound (b := fun _ ↦ 1) contDiff_const j n hR)
  refine ⟨C, N, hC, fun y t hy ht ↦ ?_⟩
  have hcoord : |y.2| ≤ R := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le y).trans hy
  exact (norm_iteratedFDeriv_scalar_snd_le (amplitude_contDiff j ht) n y).trans
    (hbound y.2 t hcoord ht)

/-- The kernel without its exponential factor: amplitude times the profile at the substituted
point. -/
def rawKernel (j : ℕ) (b : E × ℝ → ℝ) (y : E × ℝ) (t : ℝ) : ℝ :=
  amplitude j y.2 t * b (transform t y)

/-- The normalized flat kernel `½ e^{-ct} (1 + x² t)^{(j-3)/2} b(y, x / √(1 + x² t))`. -/
@[expose] def kernel (c : ℝ) (j : ℕ) (b : E × ℝ → ℝ) (y : E × ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-c * t) *
    (denominator y.2 t ^ j / denominator y.2 t ^ 3) *
    b (y.1, coordinate y.2 t)

/-- The raw kernel is smooth in `(y, x)` for `t ≥ 0`. -/
private theorem rawKernel_contDiff (j : ℕ) {b : E × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun y ↦ rawKernel j b y t) :=
  ((amplitude_contDiff j ht).comp contDiff_snd).mul (hb.comp (transform_contDiff ht))

/-- The profile composed with the coordinate transform has polynomially bounded
total derivatives, using only profile jets through the requested order. -/
private theorem profile_comp_derivative_bound {b : E × ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (n : ℕ) {R : ℝ} (hR : 0 ≤ R) {B : ℝ} (hB : 0 ≤ B)
    (hjets : ∀ k ≤ n, ∀ z : E × ℝ, ‖z‖ ≤ R → ‖iteratedFDeriv ℝ k b z‖ ≤ B) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ y : E × ℝ, ∀ t : ℝ,
      ‖y‖ ≤ R → 0 ≤ t →
      ‖iteratedFDeriv ℝ n (b ∘ transform t) y‖ ≤ C * (1 + t) ^ N := by
  obtain ⟨A, M, hA, htransform⟩ := finite_polynomial_majorant
    (fun k (y : E × ℝ) t ↦ ‖iteratedFDeriv ℝ k (transform t) y‖) R n
    (fun k _ ↦ transform_derivative_bound k hR)
  refine ⟨(n.factorial : ℝ) * B * (1 + A) ^ n, M * n, by positivity, fun y t hy ht ↦ ?_⟩
  have ht1 : 1 ≤ 1 + t := by linarith
  have hpow : 1 ≤ (1 + t) ^ M := by
    simpa using pow_le_pow_right₀ ht1 (Nat.zero_le M)
  have hD : 1 ≤ (1 + A) * (1 + t) ^ M := by nlinarith
  have hcomp := norm_iteratedFDeriv_comp_le hb (transform_contDiff ht)
    (Core.natCast_le_infty n) y
    (fun k hk ↦ hjets k hk (transform t y) ((norm_transform_le ht y).trans hy))
    (D := (1 + A) * (1 + t) ^ M) (fun k hk1 hkn ↦ ?_)
  · calc
      ‖iteratedFDeriv ℝ n (b ∘ transform t) y‖ ≤
        (n.factorial : ℝ) * B * ((1 + A) * (1 + t) ^ M) ^ n := hcomp
      _ = ((n.factorial : ℝ) * B * (1 + A) ^ n) * (1 + t) ^ (M * n) := by cas
  · calc
      ‖iteratedFDeriv ℝ k (transform t) y‖ ≤ A * (1 + t) ^ M :=
        htransform k hkn y t hy ht
      _ ≤ (1 + A) * (1 + t) ^ M := by nlinarith
      _ ≤ ((1 + A) * (1 + t) ^ M) ^ k := by
        simpa only [pow_one] using pow_le_pow_right₀ hD hk1

/-- The joint derivatives of the raw kernel have polynomial growth in `t` on the ball of radius
`R`. -/
private theorem rawKernel_iteratedFDeriv_bound {b : E × ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (j n : ℕ) {R : ℝ} (hR : 0 ≤ R) {B : ℝ} (hB : 0 ≤ B)
    (hjets : ∀ k ≤ n, ∀ z : E × ℝ, ‖z‖ ≤ R → ‖iteratedFDeriv ℝ k b z‖ ≤ B) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ y : E × ℝ, ∀ t : ℝ,
      ‖y‖ ≤ R → 0 ≤ t →
      ‖iteratedFDeriv ℝ n (fun z ↦ rawKernel j b z t) y‖ ≤ C * (1 + t) ^ N := by
  obtain ⟨A, M, hA, hamp⟩ := finite_polynomial_majorant
    (fun k (y : E × ℝ) t ↦
      ‖iteratedFDeriv ℝ k (fun z : E × ℝ ↦ amplitude j z.2 t) y‖) R n
    (fun k _ ↦ amplitude_joint_derivative_bound j k hR)
  obtain ⟨D, N, hD, hprofile⟩ := finite_polynomial_majorant
    (fun k (y : E × ℝ) t ↦ ‖iteratedFDeriv ℝ k (b ∘ transform t) y‖) R n
    (fun k hk ↦ profile_comp_derivative_bound hb k hR hB
      (fun i hi z hz ↦ hjets i (hi.trans hk) z hz))
  refine ⟨2 ^ n * A * D, M + N, by positivity, fun y t hy ht ↦ ?_⟩
  have hbnd := Core.norm_iteratedFDeriv_mul_le_of_bounds
    ((amplitude_contDiff j ht).comp contDiff_snd).contDiffAt
    (hb.comp (transform_contDiff ht)).contDiffAt (Core.natCast_le_infty n) le_rfl
    (A := A * (1 + t) ^ M) (B := D * (1 + t) ^ N)
    (fun i hi ↦ hamp i hi y t hy ht) (fun i hi ↦ hprofile i hi y t hy ht)
  calc
    ‖iteratedFDeriv ℝ n (fun z ↦ rawKernel j b z t) y‖ ≤
      2 ^ n * (A * (1 + t) ^ M) * (D * (1 + t) ^ N) := hbnd
    _ = (2 ^ n * A * D) * (1 + t) ^ (M + N) := by ring

/-- Total parameter derivatives of the concrete kernel have an exponential times
polynomial majorant. No bound for kernel derivatives is assumed. -/
theorem kernel_iteratedFDeriv_bound_of_jetBounds {b : E × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (c : ℝ) (j n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {B : ℝ} (hB : 0 ≤ B)
    (hjets : ∀ k ≤ n, ∀ z : E × ℝ, ‖z‖ ≤ R → ‖iteratedFDeriv ℝ k b z‖ ≤ B) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ y : E × ℝ, ∀ t : ℝ,
      ‖y‖ ≤ R → 0 ≤ t →
      ‖iteratedFDeriv ℝ n (fun z ↦ kernel c j b z t) y‖ ≤
        C * (1 + t) ^ N * Real.exp (-c * t) := by
  obtain ⟨C, N, hC, hbound⟩ := rawKernel_iteratedFDeriv_bound hb j n hR hB hjets
  refine ⟨C / 2, N, by positivity, fun y t hy ht ↦ ?_⟩
  have heq : (fun z ↦ kernel c j b z t) =
      ((1 / 2 : ℝ) * Real.exp (-c * t)) • (fun z ↦ rawKernel j b z t) := by
    funext z
    simp only [kernel, rawKernel, amplitude, transform, Pi.smul_apply, smul_eq_mul]
    ring
  have hs : ContDiff ℝ n (fun z ↦ rawKernel j b z t) :=
    (rawKernel_contDiff j hb ht).of_le (Core.natCast_le_infty n)
  rw [heq, iteratedFDeriv_const_smul_apply hs.contDiffAt, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hbound y t hy ht) (by positivity)).trans_eq (by ring)

end NavierStokes.ParametricKernelBounds
