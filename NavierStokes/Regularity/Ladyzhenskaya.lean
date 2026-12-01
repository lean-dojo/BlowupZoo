/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Algebra.Order.Chebyshev
import NavierStokes.Regularity.Calculus
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
import PDE.Analysis.MeasureTheory.Lp.IntegralPower
import PDE.FDeriv.PartialDeriv.Energy
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Support
import PDE.Spaces.Sobolev.Inequalities.Ladyzhenskaya.Smooth
import PDE.Spaces.Sobolev.Inequalities.Morrey.FiniteExponent.Embedding
import Questions.NavierStokes

/-!
# Ladyzhenskaya's inequality and the advection term on `ℝ³`

## Motivation

How large are the nonlinear term `(v · ∇)v` of the Navier–Stokes equations and its first
derivatives in `L²(ℝ³)`, in terms of the `L²` norms of `v` and of its derivatives, with explicit
constants? The module is general: its statements are about maps and fields on `ℝ³` and use no
equation. The results that use it answer question `force` (Hou's second question; thought
experiment `force-size`): the differential inequalities of `NavierStokes.Regularity.Enstrophy`
and, through them, the necessary bounds for the force of every flow of Theorem 1.1 in
`NavierStokes.Regularity.ForceBound`.

## The idea

Ladyzhenskaya's inequality bounds the `L⁴` norm of a function on `ℝ³` by its `L²` norm and the
`L²` norms of its three partial derivatives. On every line parallel to a coordinate axis, the
square of the function at a point is at most the integral of `‖v‖ ‖∂ⱼv‖` along the line. The
product of the three line bounds is integrated over `ℝ³`, one variable after the other, with the
Cauchy–Schwarz inequality. This is the three-slice estimate of LeanPDE, used as it stands. For a
map `φ` into a real inner product space the line bound comes from the scalar line bound of
LeanPDE applied to `‖φ‖²`. The constant is one. The inequality of arithmetic and geometric means
turns the product of the three derivative norms into the cube of the Dirichlet energy, so
`∫ ‖v‖⁴` is bounded by the `L²` norm and the Dirichlet energy.

For a smooth compactly supported field `v` on `ℝ³`, the advection term is pointwise at most
`‖v‖` times the size of the gradient. So its `L²` norm is bounded by the `L⁴` norms of `v` and of
its first derivatives, and these by Ladyzhenskaya's inequality. The first derivatives of the
advection term are treated in the same way after the product rule. The bounds are in terms of
`∫ ‖v‖²` and the sums of the squared `L²` norms of the derivatives of `v` of order one, two and
three, with explicit constants. Morrey's inequality with exponent four bounds the field itself
uniformly in terms of the first three of these quantities.

## Main results

Here `E = ∫ ‖v‖²`, `Y = ∑ᵢ ∫ ‖∂ᵢv‖²`, `Z = ∑ᵢⱼ ∫ ‖∂ⱼ∂ᵢv‖²` and `W = ∑ᵢⱼₖ ∫ ‖∂ₖ∂ᵢ∂ⱼv‖²`.

* **general lemma** `NavierStokesR3.Regularity.integral_norm_pow_four_sq_le`: Ladyzhenskaya's
  inequality with constant one, for every compactly supported `C¹` map `v` from `ℝ³` into a real
  inner product space: `(∫ ‖v‖⁴)² ≤ (∫ ‖v‖²) ∏ⱼ ∫ ‖∂ⱼv‖²`.
* **general lemma** `NavierStokesR3.Regularity.integral_norm_pow_four_sq_le_dirichlet`: for the same
  maps, `27 (∫ ‖v‖⁴)² ≤ (∫ ‖v‖²) (∑ⱼ ∫ ‖∂ⱼv‖²)³`.
* **general lemma** `NavierStokesR3.Regularity.advection_l2_pow_four_le`: for every smooth compactly
  supported field `v` on `ℝ³`, `27 (∫ ‖(v · ∇)v‖²)⁴ ≤ E Y⁴ Z³`.
* **general lemma** `NavierStokesR3.Regularity.exists_partialDeriv_advection_l2_le`: for the same
  fields, `∑ᵢ ∫ ‖∂ᵢ((v · ∇)v)‖² ≤ 2 (a + b)` for some reals `a, b ≥ 0` with `a² ≤ 3 Y Z³` and
  `b⁴ ≤ 9 E Y³ Z W³`.
* **general lemma** `NavierStokesR3.Regularity.exists_norm_le_of_energies_le`: for all reals `E₀`,
  `Y₀`, `Z₀` there is one constant `C` such that every smooth compactly supported field `v` on `ℝ³`
  with `E ≤ E₀`, `Y ≤ Y₀` and `Z ≤ Z₀` has `‖v x‖ ≤ C` at every point `x`.

## Relations

* Uses, of LeanPDE: the scalar line bound
  `SobolevSpace.Inequalities.two_mul_enorm_le_lintegral_enorm_deriv`, the three-slice estimate
  `SobolevSpace.Inequalities.lintegral_pow_four_sq_le_of_lineBounds`, and Morrey's inequality
  with a finite exponent, `SobolevSpace.norm_apply_le_eLpNorm_add_finiteMorrey`.
* Uses `dirichlet` and `dirichlet_nonneg` of `NavierStokes.Regularity.Calculus`.
* `integral_norm_pow_four_sq_le` generalizes
  `SobolevSpace.Inequalities.lintegral_enorm_pow_four_sq_le_of_contDiff` of LeanPDE from real
  functions to maps into a real inner product space, and states it with Bochner integrals. It is
  proved from the same two ingredients and does not use that theorem. LeanPDE contains scalar
  forms and vector energy forms; this module gives the form with the product of the three
  coordinate derivatives for every real inner product space.
* Inside the module: `integral_norm_pow_four_sq_le_dirichlet` is a corollary of
  `integral_norm_pow_four_sq_le`, and `advection_l2_pow_four_le`,
  `exists_partialDeriv_advection_l2_le` and `exists_norm_le_of_energies_le` use it.
* `NavierStokes.Regularity.Enstrophy` uses `advection_l2_pow_four_le` (in
  `exists_deriv_dissipation_le`) and `exists_partialDeriv_advection_l2_le` (in
  `exists_deriv_palinstrophy_le`). `NavierStokes.Regularity.ForceBound` uses
  `exists_norm_le_of_energies_le` (in `exists_norm_le_of_dissipation_le`).

## What stays open

* No constant is shown to be optimal. The constants are those of the proof.
* The maps are `C¹` with compact support, and the fields of the advection term are smooth with
  compact support. Sobolev classes are not treated here.
* `exists_norm_le_of_energies_le` states that a constant exists and gives no formula for it. The
  proof takes `2 ((1 + E₀ Y₀³) c₁ + 9 c₂ (1 + Y₀ Z₀³))`, where `c₁` and `c₂` are the real values
  of the constants `SobolevSpace.morreyUnitBallLpFactor 3 4` and
  `SobolevSpace.finiteMorreyCoefficientE 3 4 (4 / 3)` of LeanPDE's Morrey estimate.
* The Sobolev inequality `‖u‖₆ ≤ C ‖∇u‖₂`, which gives the classical cubic enstrophy inequality,
  is not used and not proved here.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff InnerProductSpace ENNReal

namespace NavierStokesR3.Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Ladyzhenskaya's inequality -/

/-- The line bound for maps into a real inner product space: `‖φ(s)‖² ≤ ∫ ‖φ‖ ‖φ'‖` for a
compactly supported `C¹` map `φ` on the line. -/
private theorem eNorm_sq_le_lintegral_eNorm_mul_eNorm_deriv {φ : ℝ → E} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (s : ℝ) :
    ‖φ s‖ₑ ^ 2 ≤ ∫⁻ y, ‖φ y‖ₑ * ‖deriv φ y‖ₑ := by
  have hsq : ContDiff ℝ 1 (fun y ↦ ‖φ y‖ ^ 2) := hφ.norm_sq ℝ
  have hsqc : HasCompactSupport (fun y ↦ ‖φ y‖ ^ 2) :=
    hφc.comp_left (g := fun z : E ↦ ‖z‖ ^ 2) (by simp)
  have hd (y : ℝ) : deriv (fun y ↦ ‖φ y‖ ^ 2) y = 2 * ⟪φ y, deriv φ y⟫_ℝ :=
    ((hφ.differentiable one_ne_zero y).hasDerivAt.norm_sq).deriv
  have h := SobolevSpace.Inequalities.two_mul_enorm_le_lintegral_enorm_deriv hsq hsqc s
  simp_rw [hd] at h
  have hint : ∫⁻ y, ‖2 * ⟪φ y, deriv φ y⟫_ℝ‖ₑ ≤ 2 * ∫⁻ y, ‖φ y‖ₑ * ‖deriv φ y‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [eNorm_mul]
    gcongr
    · rw [Real.eNorm_eq_ofReal_abs]
      norm_num
    · exact eNorm_inner_le_eNorm _ _
  have h2 := h.trans hint
  rw [eNorm_pow, eNorm_norm] at h2
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2

/-- The line bound in direction `j` at a point of `ℝ^n` for a compactly supported `C¹` map `u`
into a real inner product space: `‖u(x)‖²` is at most the integral of `‖u‖ ‖∂ⱼu‖` along the
coordinate line through `x` in direction `j`. -/
private theorem eNorm_sq_le_lintegral_coordinateLine {n : ℕ} {u : ℝ^n → E}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) (j : Fin n) (x : ℝ^n) :
    ‖u x‖ₑ ^ 2 ≤
      ∫⁻ s, ‖u (PDE.coordinateLine j x s)‖ₑ * ‖(∂[j] u) (PDE.coordinateLine j x s)‖ₑ := by
  have hφ : ContDiff ℝ 1 (u ∘ PDE.coordinateLine j x) :=
    hu.comp ((PDE.contDiff_coordinateLine j x).of_le (by exact_mod_cast le_top))
  have hφc : HasCompactSupport (u ∘ PDE.coordinateLine j x) := by
    have hK : IsCompact ((fun y : ℝ^n ↦ y j) '' tsupport u) :=
      huc.image (EuclideanSpace.proj j).continuous
    refine HasCompactSupport.intro hK fun s hs ↦ ?_
    by_contra hne
    exact hs ⟨PDE.coordinateLine j x s, subset_tsupport _ hne,
      PDE.coordinateLine_apply_same j x s⟩
  have hderiv (s : ℝ) :
      deriv (u ∘ PDE.coordinateLine j x) s = (∂[j] u) (PDE.coordinateLine j x s) :=
    (((hu.differentiable one_ne_zero) (PDE.coordinateLine j x s)).hasFDerivAt.comp_hasDerivAt s
      (PDE.hasDerivAt_coordinateLine j x s)).deriv
  have h := eNorm_sq_le_lintegral_eNorm_mul_eNorm_deriv hφ hφc (x j)
  simp only [hderiv, comp_apply, PDE.coordinateLine_self] at h
  exact h

open SobolevSpace.Inequalities in
/-- Ladyzhenskaya's inequality with constant one in lower Lebesgue integrals, for compactly
supported `C¹` maps from `ℝ³` into a real inner product space:
`(∫ ‖v‖⁴)² ≤ (∫ ‖v‖²) (∫ ‖∂₀v‖²) (∫ ‖∂₁v‖²) (∫ ‖∂₂v‖²)`. -/
private theorem lintegral_eNorm_pow_four_sq_le {v : ℝ^3 → E} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) :
    (∫⁻ x, ‖v x‖ₑ ^ 4) ^ 2 ≤ (∫⁻ x, ‖v x‖ₑ ^ 2) * ∏ j : Fin 3, ∫⁻ x, ‖∂[j] v x‖ₑ ^ 2 := by
  have hg : Measurable fun p ↦ ‖v (cartesianEquivThree p)‖ₑ :=
    hv.continuous.eNorm.measurable.comp cartesianEquivThree.measurable
  have hd (j : Fin 3) : Measurable fun p ↦ ‖∂[j] v (cartesianEquivThree p)‖ₑ :=
    (hv.continuous_partialDeriv j).eNorm.measurable.comp cartesianEquivThree.measurable
  have h := lintegral_pow_four_sq_le_of_lineBounds hg (hd 0) (hd 1) (hd 2)
    (fun a q ↦ by
      simpa only [coordinateLine_zero_cartesianEquivThree] using
        eNorm_sq_le_lintegral_coordinateLine hv hvc 0 (cartesianEquivThree (a, q.1, q.2)))
    (fun a b c ↦ by
      simpa only [coordinateLine_one_cartesianEquivThree] using
        eNorm_sq_le_lintegral_coordinateLine hv hvc 1 (cartesianEquivThree (a, b, c)))
    (fun a b c ↦ by
      simpa only [coordinateLine_two_cartesianEquivThree] using
        eNorm_sq_le_lintegral_coordinateLine hv hvc 2 (cartesianEquivThree (a, b, c)))
  simp only [lintegral_comp_cartesianEquivThree (fun x ↦ ‖v x‖ₑ ^ 4),
    lintegral_comp_cartesianEquivThree (fun x ↦ ‖v x‖ₑ ^ 2),
    lintegral_comp_cartesianEquivThree (fun x ↦ ‖(∂[0] v) x‖ₑ ^ 2),
    lintegral_comp_cartesianEquivThree (fun x ↦ ‖(∂[1] v) x‖ₑ ^ 2),
    lintegral_comp_cartesianEquivThree (fun x ↦ ‖(∂[2] v) x‖ₑ ^ 2)] at h
  rw [Fin.prod_univ_three]
  calc _ ≤ _ := h
    _ = _ := by ring

/-- For a map in `Lⁿ`, `n ≠ 0`, the lower Lebesgue integral of the `n`th power of the norm is
the Bochner integral. -/
private theorem lintegral_eNorm_pow_eq_ofReal {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {f : X → F} {n : ℕ} (hf : MemLp f n μ)
    (hn : n ≠ 0) : ∫⁻ x, ‖f x‖ₑ ^ n ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ n ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow hn)
    (ae_of_all _ fun x ↦ pow_nonneg (norm_nonneg _) n)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The partial derivatives of a compactly supported `C¹` map on `ℝⁿ` are in every `Lᵖ`. -/
private theorem memLp_partialDeriv_of_hasCompactSupport {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℝ^n → F} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (i : Fin n) (p : ℝ≥0∞) : MemLp (∂[i] v) p volume :=
  (hv.continuous_partialDeriv i).memLp_of_hasCompactSupport (hvc.partialDeriv i)

/-- **Ladyzhenskaya's inequality with constant one** for compactly supported `C¹` maps from
`ℝ³` into a real inner product space:
`(∫ ‖v‖⁴)² ≤ (∫ ‖v‖²) (∫ ‖∂₀v‖²) (∫ ‖∂₁v‖²) (∫ ‖∂₂v‖²)`.

Why it matters: it bounds the advection term and its first derivatives in `L²` with explicit
constants (`advection_l2_pow_four_le`, `exists_partialDeriv_advection_l2_le`), and so makes the
constants of the force bounds of `NavierStokes.Regularity.ForceBound` explicit.
Proof idea: the same inequality in lower Lebesgue integrals, from the line bound
`‖v‖² ≤ ∫ ‖v‖ ‖∂ⱼv‖` on every coordinate line and the three-slice estimate of LeanPDE. A `C¹` map
with compact support and its derivatives are in every `Lᵖ`, so the integrals are finite and
equal the Bochner integrals. -/
@[answers force : lemma]
theorem integral_norm_pow_four_sq_le {v : ℝ^3 → E} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) :
    (∫ x, ‖v x‖ ^ 4) ^ 2 ≤ (∫ x, ‖v x‖ ^ 2) * ∏ j : Fin 3, ∫ x, ‖∂[j] v x‖ ^ 2 := by
  have h := lintegral_eNorm_pow_four_sq_le hv hvc
  rw [lintegral_eNorm_pow_eq_ofReal (n := 4)
      (hv.continuous.memLp_of_hasCompactSupport hvc) (by norm_num),
    lintegral_eNorm_pow_eq_ofReal (n := 2)
      (hv.continuous.memLp_of_hasCompactSupport hvc) two_ne_zero,
    Finset.prod_congr rfl fun j _ ↦ lintegral_eNorm_pow_eq_ofReal (n := 2)
      (memLp_partialDeriv_of_hasCompactSupport hv hvc j _) two_ne_zero,
    ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _,
    ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ by positivity),
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))).mp h

/-- The inequality of arithmetic and geometric means for three nonnegative reals:
`27 a b c ≤ (a + b + c)³`. -/
private theorem mul_mul_le_add_add_pow_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (a - c))) (sq_nonneg (b - c)))]

/-- Ladyzhenskaya's inequality with the Dirichlet energy, for compactly supported `C¹` maps from
`ℝ³` into a real inner product space: `27 (∫ ‖v‖⁴)² ≤ (∫ ‖v‖²) (∑ⱼ ∫ ‖∂ⱼv‖²)³`.

Why it matters: this is the form that the bounds for the advection term and for the speed use.
Proof idea: `integral_norm_pow_four_sq_le` and the inequality of arithmetic and geometric means
for three nonnegative reals, `27 a b c ≤ (a + b + c)³`. -/
theorem integral_norm_pow_four_sq_le_dirichlet {v : ℝ^3 → E} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) :
    27 * (∫ x, ‖v x‖ ^ 4) ^ 2 ≤ (∫ x, ‖v x‖ ^ 2) * dirichlet v ^ 3 := by
  have h := integral_norm_pow_four_sq_le hv hvc
  have hy (j : Fin 3) : 0 ≤ ∫ x, ‖∂[j] v x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hE : 0 ≤ ∫ x, ‖v x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hamgm := mul_mul_le_add_add_pow_three (hy 0) (hy 1) (hy 2)
  rw [Fin.prod_univ_three] at h
  rw [dirichlet, Fin.sum_univ_three]
  calc 27 * (∫ x, ‖v x‖ ^ 4) ^ 2
      ≤ (∫ x, ‖v x‖ ^ 2) * (27 * ((∫ x, ‖∂[0] v x‖ ^ 2) * (∫ x, ‖∂[1] v x‖ ^ 2) *
          ∫ x, ‖∂[2] v x‖ ^ 2)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hamgm hE

/-- Ladyzhenskaya's inequality with upper bounds for the two factors: if `∫ ‖v‖² ≤ M` and the
Dirichlet energy of `v` is at most `N`, then `27 (∫ ‖v‖⁴)² ≤ M N³`. -/
private theorem integral_norm_pow_four_sq_le_of_le {v : ℝ^3 → E} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) {M N : ℝ} (hM : ∫ x, ‖v x‖ ^ 2 ≤ M) (hN : dirichlet v ≤ N) :
    27 * (∫ x, ‖v x‖ ^ 4) ^ 2 ≤ M * N ^ 3 :=
  (integral_norm_pow_four_sq_le_dirichlet hv hvc).trans
    (mul_le_mul hM (pow_le_pow_left₀ (dirichlet_nonneg v) hN 3)
      (pow_nonneg (dirichlet_nonneg v) 3) ((integral_nonneg fun _ ↦ sq_nonneg _).trans hM))

/-- Each `∫ ‖∂ᵢv‖²` is at most the Dirichlet energy of `v`. -/
private theorem integral_norm_sq_partialDeriv_le_dirichlet (v : ℝ^3 → E) (i : Fin 3) :
    ∫ x, ‖∂[i] v x‖ ^ 2 ≤ dirichlet v :=
  Finset.single_le_sum (f := fun j ↦ ∫ x, ‖∂[j] v x‖ ^ 2)
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- The Dirichlet energy of one first derivative `∂ᵢv` is at most the sum over all `i`. -/
private theorem dirichlet_partialDeriv_le_sum (v : ℝ^3 → E) (i : Fin 3) :
    dirichlet (∂[i] v) ≤ ∑ j : Fin 3, dirichlet (∂[j] v) :=
  Finset.single_le_sum (f := fun j ↦ dirichlet (∂[j] v)) (fun _ _ ↦ dirichlet_nonneg _)
    (Finset.mem_univ i)

/-- The Dirichlet energy of one second derivative `∂ₖ∂ᵢv` is at most the sum over all `k`
and `i`. -/
private theorem dirichlet_partialDeriv_partialDeriv_le_sum (v : ℝ^3 → E) (k i : Fin 3) :
    dirichlet (∂[k] (∂[i] v)) ≤ ∑ j : Fin 3, ∑ l : Fin 3, dirichlet (∂[j] (∂[l] v)) :=
  (Finset.single_le_sum (f := fun l ↦ dirichlet (∂[k] (∂[l] v)))
    (fun _ _ ↦ dirichlet_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun j ↦ ∑ l : Fin 3, dirichlet (∂[j] (∂[l] v)))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dirichlet_nonneg _) (Finset.mem_univ k))

/-! ### Products of squared norms -/

section Lp

variable {X F G : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedAddCommGroup G]

/-- The squared norm of a map in `L⁴` is in `L²`. -/
private theorem memLp_two_norm_sq {f : X → F} (hf : MemLp f 4 μ) :
    MemLp (fun x ↦ ‖f x‖ ^ 2) 2 μ := by
  refine (memLp_two_iff_integrable_sq (f := fun x ↦ ‖f x‖ ^ 2)
    (hf.aestronglyMeasurable.norm.pow 2)).mpr ?_
  simpa only [← pow_mul] using hf.integrable_norm_pow (p := 4) (by norm_num)

/-- The product of the squared norms of two maps in `L⁴` is integrable. -/
private theorem integrable_norm_sq_mul_norm_sq {f : X → F} {g : X → G} (hf : MemLp f 4 μ)
    (hg : MemLp g 4 μ) : Integrable (fun x ↦ ‖f x‖ ^ 2 * ‖g x‖ ^ 2) μ :=
  (memLp_two_norm_sq hf).integrable_mul (memLp_two_norm_sq hg)

/-- Cauchy-Schwarz for the squared norms of two maps in `L⁴`:
`(∫ ‖f‖² ‖g‖²)² ≤ (∫ ‖f‖⁴) (∫ ‖g‖⁴)`. -/
private theorem sq_integral_norm_sq_mul_norm_sq_le {f : X → F} {g : X → G} (hf : MemLp f 4 μ)
    (hg : MemLp g 4 μ) :
    (∫ x, ‖f x‖ ^ 2 * ‖g x‖ ^ 2 ∂μ) ^ 2 ≤ (∫ x, ‖f x‖ ^ 4 ∂μ) * ∫ x, ‖g x‖ ^ 4 ∂μ := by
  have h := sq_integral_inner_le_integral_norm_sq_mul (memLp_two_norm_sq hg)
    (memLp_two_norm_sq hf)
  simp only [RCLike.inner_apply, conj_trivial, norm_pow, norm_norm, ← pow_mul,
    Nat.reduceMul] at h
  rw [mul_comm]
  exact h

end Lp

/-! ### Inequalities between real numbers -/

/-- If `s² ≤ A B`, `27 A² ≤ P` and `27 B² ≤ Q` then `(27 s²)² ≤ P Q`. -/
private theorem sq_mul_sq_le_mul {s A B P Q : ℝ} (hs : s ^ 2 ≤ A * B) (hP : 27 * A ^ 2 ≤ P)
    (hQ : 27 * B ^ 2 ≤ Q) : (27 * s ^ 2) ^ 2 ≤ P * Q := by
  have h1 : (s ^ 2) ^ 2 ≤ (A * B) ^ 2 := pow_le_pow_left₀ (sq_nonneg s) hs 2
  have h2 : (27 * A ^ 2) * (27 * B ^ 2) ≤ P * Q :=
    mul_le_mul hP hQ (by positivity) ((by positivity : (0 : ℝ) ≤ 27 * A ^ 2).trans hP)
  calc (27 * s ^ 2) ^ 2 = 729 * (s ^ 2) ^ 2 := by ring
    _ ≤ 729 * (A * B) ^ 2 := by gcongr
    _ = (27 * A ^ 2) * (27 * B ^ 2) := by ring
    _ ≤ P * Q := h2

/-- The power mean inequality for three nonnegative reals: `(∑ᵢ sᵢ)⁴ ≤ 27 ∑ᵢ sᵢ⁴`. -/
private theorem sum_pow_four_le {s : Fin 3 → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (∑ i, s i) ^ 4 ≤ 27 * ∑ i, s i ^ 4 := by
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := s) (fun i _ ↦ hs i) 3
  norm_num at h
  exact h

/-- Nine nonnegative reals `xᵢₖ` with `(27 xᵢₖ²)² ≤ R` satisfy `(∑ᵢ ∑ₖ xᵢₖ)⁴ ≤ 9 R`. -/
private theorem sum_sum_pow_four_le {x : Fin 3 → Fin 3 → ℝ} {R : ℝ} (hx0 : ∀ i k, 0 ≤ x i k)
    (hx : ∀ i k, (27 * x i k ^ 2) ^ 2 ≤ R) : (∑ i, ∑ k, x i k) ^ 4 ≤ 9 * R := by
  have hrow (i : Fin 3) : (∑ k, x i k) ^ 4 ≤ R / 9 := by
    have h := sum_pow_four_le (hx0 i)
    simp only [Fin.sum_univ_three] at h ⊢
    linarith [hx i 0, hx i 1, hx i 2]
  have h := sum_pow_four_le (s := fun i ↦ ∑ k, x i k)
    fun i ↦ Finset.sum_nonneg fun k _ ↦ hx0 i k
  rw [Fin.sum_univ_three (fun i ↦ (∑ k, x i k) ^ 4)] at h
  linarith [hrow 0, hrow 1, hrow 2]

/-- Nine nonnegative reals `xᵢₖ` with `(27 xᵢₖ²)² ≤ P²`, `P ≥ 0`, satisfy
`(∑ᵢ ∑ₖ xᵢₖ)² ≤ 3 P`. -/
private theorem sum_sum_sq_le {x : Fin 3 → Fin 3 → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hx0 : ∀ i k, 0 ≤ x i k) (hx : ∀ i k, (27 * x i k ^ 2) ^ 2 ≤ P * P) :
    (∑ i, ∑ k, x i k) ^ 2 ≤ 3 * P := by
  refine (sq_le_sq₀ (sq_nonneg _) (mul_nonneg zero_le_three hP)).mp ?_
  calc ((∑ i, ∑ k, x i k) ^ 2) ^ 2 = (∑ i, ∑ k, x i k) ^ 4 := by ring
    _ ≤ 9 * (P * P) := sum_sum_pow_four_le hx0 hx
    _ = (3 * P) ^ 2 := by ring

/-- If `27 A² ≤ P` then `A ≤ 1 + P`. -/
private theorem le_one_add_of_sq_le {A P : ℝ} (h : 27 * A ^ 2 ≤ P) : A ≤ 1 + P := by
  nlinarith [sq_nonneg (A - 1 / 2), sq_nonneg A]

/-! ### The advection term -/

/-- `‖Df(x) w‖² ≤ ‖w‖² ∑ₖ ‖∂ₖf(x)‖²` for a map `f` on `ℝⁿ` and a vector `w`. -/
private theorem norm_fderiv_apply_sq_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ^n → F) (x w : ℝ^n) :
    ‖fderiv ℝ f x w‖ ^ 2 ≤ ‖w‖ ^ 2 * ∑ k, ‖∂[k] f x‖ ^ 2 :=
  calc ‖fderiv ℝ f x w‖ ^ 2 ≤ (‖fderiv ℝ f x‖ * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ f x).le_opNorm w) 2
    _ = ‖w‖ ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by ring
    _ ≤ ‖w‖ ^ 2 * ∑ k, ‖∂[k] f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (PDE.norm_fderiv_sq_le_sum_norm_partialDeriv_sq f x)
          (sq_nonneg _)

/-- The real-number step in the `L²` bound of the advection term. With `S ≤ ∑ᵢ sᵢ`,
`sᵢ² ≤ A Bᵢ`, `27 A² ≤ E Y³`, `27 Bᵢ² ≤ yᵢ zᵢ³`, `∑ᵢ yᵢ = Y` and `zᵢ ≤ Z` (three indices, and
`E`, `S`, `sᵢ`, `yᵢ`, `zᵢ` nonnegative), `27 S⁴ ≤ E Y⁴ Z³`. -/
private theorem advection_bound_of_parts {E Y Z A S : ℝ} {s B y z : Fin 3 → ℝ} (hE : 0 ≤ E)
    (hS0 : 0 ≤ S) (hS : S ≤ ∑ i, s i) (hs0 : ∀ i, 0 ≤ s i) (hs : ∀ i, s i ^ 2 ≤ A * B i)
    (hA : 27 * A ^ 2 ≤ E * Y ^ 3) (hB : ∀ i, 27 * B i ^ 2 ≤ y i * z i ^ 3)
    (hy0 : ∀ i, 0 ≤ y i) (hz0 : ∀ i, 0 ≤ z i) (hy : ∑ i, y i = Y) (hz : ∀ i, z i ≤ Z) :
    27 * S ^ 4 ≤ E * Y ^ 4 * Z ^ 3 := by
  have hY : 0 ≤ Y := hy ▸ Finset.sum_nonneg fun i _ ↦ hy0 i
  have hterm (i : Fin 3) : 729 * s i ^ 4 ≤ E * Y ^ 3 * Z ^ 3 * y i := by
    have hz3 : z i ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (hz0 i) (hz i) 3
    calc 729 * s i ^ 4 = (27 * s i ^ 2) ^ 2 := by ring
      _ ≤ E * Y ^ 3 * (y i * z i ^ 3) := sq_mul_sq_le_mul (hs i) hA (hB i)
      _ ≤ E * Y ^ 3 * (y i * Z ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz3 (hy0 i))
          (mul_nonneg hE (pow_nonneg hY 3))
      _ = E * Y ^ 3 * Z ^ 3 * y i := by ring
  calc 27 * S ^ 4 ≤ 27 * (∑ i, s i) ^ 4 := by gcongr
    _ ≤ 27 * (27 * ∑ i, s i ^ 4) := by gcongr; exact sum_pow_four_le hs0
    _ = ∑ i, 729 * s i ^ 4 := by rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext i; ring
    _ ≤ ∑ i, E * Y ^ 3 * Z ^ 3 * y i := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = E * Y ^ 4 * Z ^ 3 := by rw [← Finset.mul_sum, hy]; ring

/-- **The advection term in `L²`.** For a smooth compactly supported field `v` on `ℝ³`,
`27 (∫ ‖(v · ∇)v‖²)⁴ ≤ (∫ ‖v‖²) (∑ᵢ ∫ ‖∂ᵢv‖²)⁴ (∑ᵢⱼ ∫ ‖∂ⱼ∂ᵢv‖²)³`.

Why it matters: it is the bound for the nonlinear term in `exists_deriv_dissipation_le`, and the
reason why that inequality is quartic in the Dirichlet energy and carries `∫ ‖v‖²`.
Proof idea: pointwise `‖(v · ∇)v‖² ≤ ‖v‖² ∑ᵢ ‖∂ᵢv‖²`. The Cauchy–Schwarz inequality bounds each
`∫ ‖v‖² ‖∂ᵢv‖²` by the fourth powers of `v` and of `∂ᵢv`, and
`integral_norm_pow_four_sq_le_dirichlet` bounds these. -/
theorem advection_l2_pow_four_le {v : ℝ^3 → ℝ^3} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) :
    27 * (∫ x, ‖fderiv ℝ v x (v x)‖ ^ 2) ^ 4 ≤
      (∫ x, ‖v x‖ ^ 2) * dirichlet v ^ 4 * (∑ i : Fin 3, dirichlet (∂[i] v)) ^ 3 := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have h1 (i : Fin 3) : ContDiff ℝ 1 (∂[i] v) := (hv.partialDeriv i).of_le (by simp)
  have hL : MemLp v 4 volume := hv.continuous.memLp_of_hasCompactSupport hvc
  have hL1 (i : Fin 3) : MemLp (∂[i] v) 4 volume :=
    memLp_partialDeriv_of_hasCompactSupport hv1 hvc i 4
  have hint (i : Fin 3) := integrable_norm_sq_mul_norm_sq hL (hL1 i)
  -- the pointwise Cauchy-Schwarz inequality `‖(v · ∇)v‖² ≤ ‖v‖² ∑ᵢ ‖∂ᵢv‖²`
  have hS : ∫ x, ‖fderiv ℝ v x (v x)‖ ^ 2 ≤
      ∑ i : Fin 3, ∫ x, ‖v x‖ ^ 2 * ‖∂[i] v x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ hint i]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_finsetSum _ fun i _ ↦ hint i) (ae_of_all _ fun x ↦ ?_)
    simp only [← Finset.mul_sum]
    exact norm_fderiv_apply_sq_le v x (v x)
  exact advection_bound_of_parts (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _) hS
    (fun i ↦ integral_nonneg fun _ ↦ by positivity)
    (fun i ↦ sq_integral_norm_sq_mul_norm_sq_le hL (hL1 i))
    (integral_norm_pow_four_sq_le_dirichlet hv1 hvc)
    (fun i ↦ integral_norm_pow_four_sq_le_dirichlet (h1 i) (hvc.partialDeriv i))
    (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun i ↦ dirichlet_nonneg _) rfl
    (dirichlet_partialDeriv_le_sum v)

/-! ### The first derivatives of the advection term -/

/-- The product rule for the advection term of a `C²` field on `ℝⁿ`:
`∂ᵢ((v · ∇)v) = (v · ∇)∂ᵢv + (∂ᵢv · ∇)v`. -/
private theorem partialDeriv_advection {n : ℕ} {v : ℝ^n → ℝ^n} (hv : ContDiff ℝ 2 v)
    (i : Fin n) (x : ℝ^n) :
    ∂[i] (fun y ↦ fderiv ℝ v y (v y)) x =
      fderiv ℝ (∂[i] v) x (v x) + fderiv ℝ v x (∂[i] v x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hsymm := hv.contDiffAt.isSymmSndFDerivAt (x := x) (by norm_num)
  have hleft : ∂[i] (fun y ↦ fderiv ℝ v y (v y)) x =
      fderiv ℝ v x (∂[i] v x) +
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (v x) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ v y (v y)) x (EuclideanSpace.single i 1) = _
    rw [fderiv_clm_apply hd hv1]
    rfl
  have hright : fderiv ℝ (∂[i] v) x (v x) =
      fderiv ℝ (fderiv ℝ v) x (v x) (EuclideanSpace.single i 1) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single i 1)) x (v x) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hleft, hright, add_comm, hsymm.eq]

/-- **The first derivatives of the advection term in `L²`.** For a smooth compactly supported
field `v` on `ℝ³`, `∑ᵢ ∫ ‖∂ᵢ((v · ∇)v)‖² ≤ 2 (a + b)` with `a² ≤ 3 Y Z³` and
`b⁴ ≤ 9 E Y³ Z W³`, where `E = ∫ ‖v‖²`, `Y`, `Z`, `W` are the sums of the squared `L²` norms of
the derivatives of `v` of order one, two and three.

Why it matters: it is the bound for the nonlinear term in `exists_deriv_palinstrophy_le`. The
third derivatives enter only through `b`, with the power `3/4`, so the viscous term can absorb
them.
Proof idea: the product rule `∂ᵢ((v · ∇)v) = (v · ∇)∂ᵢv + (∂ᵢv · ∇)v`. The number `a` collects
the products of two first derivatives and `b` the products of `v` with a second derivative;
each product is bounded as in `advection_l2_pow_four_le`. -/
theorem exists_partialDeriv_advection_l2_le {v : ℝ^3 → ℝ^3} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (∑ i : Fin 3, ∫ x, ‖∂[i] (fun y ↦ fderiv ℝ v y (v y)) x‖ ^ 2) ≤ 2 * (a + b) ∧
      a ^ 2 ≤ 3 * dirichlet v * (∑ i : Fin 3, dirichlet (∂[i] v)) ^ 3 ∧
      b ^ 4 ≤ 9 * (∫ x, ‖v x‖ ^ 2) * dirichlet v ^ 3 * (∑ i : Fin 3, dirichlet (∂[i] v)) *
        (∑ i : Fin 3, ∑ j : Fin 3, dirichlet (∂[i] (∂[j] v))) ^ 3 := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have h1 (i : Fin 3) : ContDiff ℝ ∞ (∂[i] v) := hv.partialDeriv i
  have h11 (i : Fin 3) : ContDiff ℝ 1 (∂[i] v) := (h1 i).of_le (by simp)
  have h21 (i k : Fin 3) : ContDiff ℝ 1 (∂[k] (∂[i] v)) :=
    ((h1 i).partialDeriv k).of_le (by simp)
  have hc1 (i : Fin 3) : HasCompactSupport (∂[i] v) := hvc.partialDeriv i
  have hL : MemLp v 4 volume := hv.continuous.memLp_of_hasCompactSupport hvc
  have hL1 (i : Fin 3) : MemLp (∂[i] v) 4 volume :=
    memLp_partialDeriv_of_hasCompactSupport hv1 hvc i 4
  have hL2 (i k : Fin 3) : MemLp (∂[k] (∂[i] v)) 4 volume :=
    memLp_partialDeriv_of_hasCompactSupport (h11 i) (hc1 i) k 4
  have hintA (i k : Fin 3) := integrable_norm_sq_mul_norm_sq (hL1 i) (hL1 k)
  have hintB (i k : Fin 3) := integrable_norm_sq_mul_norm_sq hL (hL2 i k)
  -- the fourth powers of `v`, of its first and of its second derivatives
  have hA := integral_norm_pow_four_sq_le_dirichlet hv1 hvc
  have hB (i : Fin 3) : 27 * (∫ x, ‖∂[i] v x‖ ^ 4) ^ 2 ≤
      dirichlet v * (∑ j : Fin 3, dirichlet (∂[j] v)) ^ 3 :=
    integral_norm_pow_four_sq_le_of_le (h11 i) (hc1 i)
      (integral_norm_sq_partialDeriv_le_dirichlet v i) (dirichlet_partialDeriv_le_sum v i)
  have hD (i k : Fin 3) : 27 * (∫ x, ‖∂[k] (∂[i] v) x‖ ^ 4) ^ 2 ≤
      (∑ j : Fin 3, dirichlet (∂[j] v)) *
        (∑ j : Fin 3, ∑ l : Fin 3, dirichlet (∂[j] (∂[l] v))) ^ 3 :=
    integral_norm_pow_four_sq_le_of_le (h21 i k) ((hc1 i).partialDeriv k)
      ((integral_norm_sq_partialDeriv_le_dirichlet (∂[i] v) k).trans
        (dirichlet_partialDeriv_le_sum v i))
      (dirichlet_partialDeriv_partialDeriv_le_sum v k i)
  refine ⟨∑ i : Fin 3, ∑ k : Fin 3, ∫ x, ‖∂[i] v x‖ ^ 2 * ‖∂[k] v x‖ ^ 2,
    ∑ i : Fin 3, ∑ k : Fin 3, ∫ x, ‖v x‖ ^ 2 * ‖∂[k] (∂[i] v) x‖ ^ 2,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      integral_nonneg fun _ ↦ by positivity,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      integral_nonneg fun _ ↦ by positivity, ?_, ?_, ?_⟩
  · -- the product rule and the pointwise Cauchy-Schwarz inequality
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← integral_finsetSum _ fun k _ ↦ hintA i k, ← integral_finsetSum _ fun k _ ↦ hintB i k,
      ← integral_add (integrable_finsetSum _ fun k _ ↦ hintA i k)
        (integrable_finsetSum _ fun k _ ↦ hintB i k), ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (((integrable_finsetSum _ fun k _ ↦ hintA i k).add
        (integrable_finsetSum _ fun k _ ↦ hintB i k)).const_mul 2) (ae_of_all _ fun x ↦ ?_)
    simp only [← Finset.mul_sum]
    rw [partialDeriv_advection (hv.of_le (by simp)) i x]
    have hp := norm_fderiv_apply_sq_le (∂[i] v) x (v x)
    have hq := norm_fderiv_apply_sq_le v x (∂[i] v x)
    have hpq := (pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (fderiv ℝ (∂[i] v) x (v x)) (fderiv ℝ v x (∂[i] v x))) 2).trans add_sq_le
    linarith
  · -- nine terms, each controlled by the fourth powers of two first derivatives
    exact (sum_sum_sq_le (mul_nonneg (dirichlet_nonneg v)
        (pow_nonneg (Finset.sum_nonneg fun j _ ↦ dirichlet_nonneg (∂[j] v)) 3))
      (fun i k ↦ integral_nonneg fun _ ↦ by positivity) fun i k ↦
        sq_mul_sq_le_mul (sq_integral_norm_sq_mul_norm_sq_le (hL1 i) (hL1 k)) (hB i)
          (hB k)).trans_eq (mul_assoc _ _ _).symm
  · -- nine terms, each controlled by the fourth powers of `v` and of a second derivative
    exact (sum_sum_pow_four_le (fun i k ↦ integral_nonneg fun _ ↦ by positivity) fun i k ↦
      sq_mul_sq_le_mul (sq_integral_norm_sq_mul_norm_sq_le hL (hL2 i k)) hA
        (hD i k)).trans_eq (by ring)

/-! ### A uniform bound from Morrey's inequality -/

/-- **Morrey's inequality in terms of integrals** for a compactly supported `C¹` function `g`
on `ℝⁿ`, `n ≥ 1`, and a natural exponent `p > n` with conjugate exponent `q`: if `∫ |g|ᵖ ≤ aᵖ`
and `∫ ‖Dg‖ᵖ ≤ bᵖ` with `a, b ≥ 0`, then `|g(x)| ≤ a c₁ + c₂ b`, where `c₁` and `c₂` are the
real values of the two constants `morreyUnitBallLpFactor n p` and
`finiteMorreyCoefficientE n p q` of LeanPDE's finite-exponent Morrey estimate. -/
private theorem norm_le_of_integral_pow_le {n p : ℕ} {q : ℝ} {g : ℝ^n → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hn : 0 < n) (hp : n < p)
    (hpq : (p : ℝ).HolderConjugate q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hga : ∫ y, ‖g y‖ ^ p ≤ a ^ p) (hgb : ∫ y, ‖fderiv ℝ g y‖ ^ p ≤ b ^ p) (x : ℝ^n) :
    ‖g x‖ ≤ a * (SobolevSpace.morreyUnitBallLpFactor n p).toReal +
      (SobolevSpace.finiteMorreyCoefficientE n p q).toReal * b := by
  have hp0 : 0 < p := hn.trans hp
  have h := SobolevSpace.norm_apply_le_eLpNorm_add_finiteMorrey g hg hgc hn
    (Nat.cast_lt.mpr hp) hpq x
  rw [SobolevSpace.finiteMorreyHolderConstantE_eq, ENNReal.toReal_mul,
    ENNReal.ofReal_natCast] at h
  have hA : (eLpNorm g p volume).toReal ≤ a := by
    refine (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg ha hp0.ne').mp ?_
    rw [toReal_eLpNorm, ← integral_norm_pow_eq_lpNorm_pow hg.continuous.aestronglyMeasurable hp0]
    exact hga
  have hB : (eLpNorm (fderiv ℝ g) p volume).toReal ≤ b := by
    refine (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg hb hp0.ne').mp ?_
    rw [toReal_eLpNorm, ← integral_norm_pow_eq_lpNorm_pow
      (hg.continuous_fderiv one_ne_zero).aestronglyMeasurable hp0]
    exact hgb
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hA ENNReal.toReal_nonneg)
    (mul_le_mul_of_nonneg_left hB ENNReal.toReal_nonneg))

/-- The components of a compactly supported `C¹` field `v` on `ℝ³` with `∫ ‖v‖⁴ ≤ a⁴` and
`3 ∑ᵢ ∫ ‖∂ᵢv‖⁴ ≤ b⁴`, `a, b ≥ 0`, are bounded by `a c₁ + c₂ b`, where `c₁` and `c₂` are the
real values of the two constants of LeanPDE's finite-exponent Morrey estimate in dimension
three with the exponents `4` and `4/3`. -/
private theorem norm_apply_le_of_integral_pow_four_le {v : ℝ^3 → ℝ^3} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hva : ∫ y, ‖v y‖ ^ 4 ≤ a ^ 4) (hvb : 3 * ∑ i : Fin 3, ∫ y, ‖∂[i] v y‖ ^ 4 ≤ b ^ 4)
    (x : ℝ^3) (k : Fin 3) :
    ‖v x k‖ ≤ a * (SobolevSpace.morreyUnitBallLpFactor 3 4).toReal +
      (SobolevSpace.finiteMorreyCoefficientE 3 4 (4 / 3)).toReal * b := by
  have hL : MemLp v 4 volume := hv.continuous.memLp_of_hasCompactSupport hvc
  have hint (i : Fin 3) : Integrable fun y ↦ ‖∂[i] v y‖ ^ 4 :=
    (memLp_partialDeriv_of_hasCompactSupport hv hvc i 4).integrable_norm_pow (p := 4)
      (by norm_num)
  have hg : ContDiff ℝ 1 fun y ↦ v y k := contDiff_euclidean.mp hv k
  have hgc : HasCompactSupport fun y ↦ v y k :=
    hvc.comp_left (g := fun w : ℝ^3 ↦ w k) (by simp)
  refine norm_le_of_integral_pow_le (p := 4) hg hgc (by norm_num) (by norm_num)
    (Real.holderConjugate_iff.mpr (by norm_num)) ha hb (le_trans ?_ hva) (le_trans ?_ hvb) x
  · exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
      (hL.integrable_norm_pow (p := 4) (by norm_num))
      (ae_of_all _ fun y ↦ pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (v y) k) 4)
  · rw [← integral_finsetSum _ fun i _ ↦ hint i, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
      ((integrable_finsetSum _ fun i _ ↦ hint i).const_mul 3) (ae_of_all _ fun y ↦ ?_)
    have h2 : ‖fderiv ℝ (fun z ↦ v z k) y‖ ^ 2 ≤ ∑ i : Fin 3, ‖∂[i] v y‖ ^ 2 := by
      refine (PDE.norm_fderiv_sq_le_sum_norm_partialDeriv_sq _ y).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← PDE.partialDeriv_apply i k (hv.differentiable one_ne_zero y)]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (∂[i] v y) k) 2
    calc ‖fderiv ℝ (fun z ↦ v z k) y‖ ^ 4 = (‖fderiv ℝ (fun z ↦ v z k) y‖ ^ 2) ^ 2 := by ring
      _ ≤ (∑ i : Fin 3, ‖∂[i] v y‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ ≤ 3 * ∑ i : Fin 3, (‖∂[i] v y‖ ^ 2) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin 3 ↦ ‖∂[i] v y‖ ^ 2)
      _ = 3 * ∑ i : Fin 3, ‖∂[i] v y‖ ^ 4 := by simp only [← pow_mul]

/-- **A bound for the speed.** Smooth compactly supported fields on `ℝ³` whose squared
`L²` norm and sums of squared `L²` norms of the first and second derivatives have prescribed
upper bounds are uniformly bounded
(Ladyzhenskaya's inequality and Morrey's inequality with exponent four). The constant depends on
the three upper bounds only.

Why it matters: it turns bounds for the energy, the Dirichlet energy and `∫ ‖Δu‖²` of a flow into
a bound for its speed (`exists_norm_le_of_dissipation_le`).
Proof idea: Ladyzhenskaya's inequality bounds `∫ ‖v‖⁴` and each `∫ ‖∂ᵢv‖⁴` by the three
quantities, and Morrey's inequality with exponent four bounds every component of `v` by these
two fourth powers. -/
theorem exists_norm_le_of_energies_le (E₀ Y₀ Z₀ : ℝ) :
    ∃ C : ℝ, ∀ v : ℝ^3 → ℝ^3, ContDiff ℝ ∞ v → HasCompactSupport v →
      (∫ x, ‖v x‖ ^ 2) ≤ E₀ → dirichlet v ≤ Y₀ → (∑ i : Fin 3, dirichlet (∂[i] v)) ≤ Z₀ →
      ∀ x, ‖v x‖ ≤ C := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (1 + E₀ * Y₀ ^ 3) *
      (SobolevSpace.morreyUnitBallLpFactor 3 4).toReal +
        (SobolevSpace.finiteMorreyCoefficientE 3 4 (4 / 3)).toReal *
          (9 * (1 + Y₀ * Z₀ ^ 3)) := ⟨_, rfl⟩
  refine ⟨2 * M, fun v hv hvc hE hY hZ x ↦ ?_⟩
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have h11 (i : Fin 3) : ContDiff ℝ 1 (∂[i] v) := (hv.partialDeriv i).of_le (by simp)
  have hY0 : 0 ≤ Y₀ := (dirichlet_nonneg v).trans hY
  -- the fourth powers of `v` and of its first derivatives
  have hA : ∫ y, ‖v y‖ ^ 4 ≤ 1 + E₀ * Y₀ ^ 3 :=
    le_one_add_of_sq_le (integral_norm_pow_four_sq_le_of_le hv1 hvc hE hY)
  have hB (i : Fin 3) : ∫ y, ‖∂[i] v y‖ ^ 4 ≤ 1 + Y₀ * Z₀ ^ 3 :=
    le_one_add_of_sq_le (integral_norm_pow_four_sq_le_of_le (h11 i) (hvc.partialDeriv i)
      ((integral_norm_sq_partialDeriv_le_dirichlet v i).trans hY)
      ((dirichlet_partialDeriv_le_sum v i).trans hZ))
  have ha1 : 1 ≤ 1 + E₀ * Y₀ ^ 3 :=
    le_add_of_nonneg_right (mul_nonneg ((integral_nonneg fun _ ↦ sq_nonneg _).trans hE)
      (pow_nonneg hY0 3))
  have hb1 : 1 ≤ 9 * (1 + Y₀ * Z₀ ^ 3) := by
    have h : 0 ≤ Y₀ * Z₀ ^ 3 := mul_nonneg hY0
      (pow_nonneg ((Finset.sum_nonneg fun i _ ↦ dirichlet_nonneg (∂[i] v)).trans hZ) 3)
    linarith
  -- every component is bounded by Morrey's inequality
  have hcomp (k : Fin 3) : ‖v x k‖ ≤ M :=
    hM ▸ norm_apply_le_of_integral_pow_four_le hv1 hvc (zero_le_one.trans ha1)
      (zero_le_one.trans hb1) (hA.trans (le_self_pow₀ ha1 (by norm_num)))
      (le_trans (by rw [Fin.sum_univ_three]; linarith [hB 0, hB 1, hB 2])
        (le_self_pow₀ hb1 (by norm_num))) x k
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hcomp 0)
  have hsq (k : Fin 3) : v x k ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (neg_le_of_abs_le (hcomp k)) (le_of_abs_le (hcomp k))
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg zero_le_two hM0) two_ne_zero).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  linarith [hsq 0, hsq 1, hsq 2, sq_nonneg M]

end NavierStokesR3.Regularity
