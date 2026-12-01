/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Parabolic.Heat.Nonlinear.DirichletBlowup
public import PDE.Analysis.Evolution.Time.WeakDerivative.RealLine
import PDE.Symbolic.PDEDerivatives
import CAS.ExactTactic
import CAS.IntegrationTactic
import FloatLib.Tactic.Interval
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Blowup for the quadratic heat equation on an interval

Diffusion spreads a solution out and a zero boundary value drains it, but neither can keep up
with the source `u²` once the solution is large in the right average. On the interval `(0, L)`
the first Dirichlet eigenfunction, normalized to integral one, is
`w (x) = π / (2 L) sin (π x / L)`, with eigenvalue `λ = (π / L)²`. `Heat.blowup` says that no
solution of `u_t - u_xx = u²` with zero boundary values exists for all time when the datum
`g ≥ 0` has `∫ w g > λ`. For the sine datum `A sin (π x / L)` the weighted average is `A π / 4`,
so `Heat.sine_blowup` excludes global solutions as soon as `A > 4 π / L²`.

The solutions are LeanPDE's `IsInteriorDirichletSquareSolution`: `C²` inside the space-time
cylinder, continuous up to its closure, zero at the two ends at positive times and equal to `g`
at time zero. `Heat.lifespan_le` bounds how long such a solution lives: with `η₀ = ∫ w g`, a
solution on `[0, T]` has `T ≤ λ⁻¹ log (η₀ / (η₀ - λ))`. For `4 sin x` on `(0, π)` this is
`log (π / (π - 1)) < 0.3832` (`Heat.sine_lifespan_le_pi`).

This is level 2 of the blowup ladder, after `Burgers.Blowup`. The moment `η (t) = ∫ w u (t)`
satisfies `η' = -λ η + ∫ w u² ≥ η² - λ η` by Jensen's inequality, which is the level-0 equation
`η' = η²` of `PowerODE.Blowup` with damping `λ`. It blows up when `η (0) > λ`, so the solution
can not live for all time. The next level, `Stretching.Blowup`, replaces the local source `u²` by
a nonlocal one.

## How it works

LeanPDE proves Kaplan's argument on any bounded open set, for any nonnegative Dirichlet
eigenfunction of integral one that is `C²` inside and continuous with zero values on the boundary,
with its lifespan bound (`HeatEquation.Nonlinear.IsInteriorDirichletSquareSolution.lifespan_le`)
and the nonexistence of global solutions
(`HeatEquation.Nonlinear.not_global_interior_square_solution`). Here we supply the eigenfunction
of the interval. `cas` computes `Δ w = -λ w` and the two integrals `∫ w = 1` and
`∫ w A sin (π x / L) = A π / 4`. Integrals over the interval in `ℝ^1` become integrals over
`(0, L)` through the coordinate map, which preserves volume, and the boundary of the interval is
contained in the two ends, where `w` vanishes.

## Main results

* `Heat.blowup`: no global solution on `(0, L)` from a datum `g ≥ 0` with `∫ w g > (π / L)²`.
* `Heat.sine_blowup_of_ratio`: a ratio `κ ≥ 0` of the moment to the eigenvalue that excludes
  global solutions on every interval excludes them from `A sin (π x / L)` once `A L² > 4 π κ`;
  `Heat.sine_blowup`, its case `κ = 1`: no global solution from `A sin (π x / L)` when
  `A > 4 π / L²`.
* `Heat.sine_blowup_pi`: on `(0, π)` the datum `13 / 10 sin x` has no global solution. Its
  threshold `4 / π` is below `13 / 10`, by `interval`.
* `Heat.lifespan_le`: a solution on `[0, T]` from `g ≥ 0` with `η₀ = ∫ w g > λ = (π / L)²` has
  `T ≤ λ⁻¹ log (η₀ / (η₀ - λ))`.
* `Heat.sine_lifespan_le_pi`: on `(0, π)` a solution from `4 sin x` lives at most
  `log (π / (π - 1)) < 0.3832`, by `interval`.
* `Heat.inv_mul_log_div_sub_le`: Kaplan's bound `a⁻¹ log (d / (d - a))` grows with the
  eigenvalue `a` and decreases with the moment `d`, for `0 < a ≤ b < c ≤ d`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §9.4.1, Theorem 1 (Blow-up for large data) and its proof,
  pp. 548-549. <https://doi.org/10.1090/gsm/019>
-/

@[expose] public noncomputable section

open MeasureTheory Set Real
open PDE (laplacian)
open HeatEquation.Nonlinear (IsInteriorDirichletSquareSolution)

namespace Heat

variable {L A : ℝ} {g : ℝ^1 → ℝ}

/-- The interval `(0, L)` as a domain in `ℝ^1`. -/
def interval (L : ℝ) : Set (ℝ^1) := {x | x 0 ∈ Ioo 0 L}

/-- The first Dirichlet eigenfunction `π / (2 L) sin (π x / L)` of `(0, L)`, normalized to have
integral one. -/
def eigenfunction (L : ℝ) (x : ℝ^1) : ℝ := π / (2 * L) * sin (π * x 0 / L)

theorem isOpen_interval : IsOpen (interval L) :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

theorem isBounded_interval : Bornology.IsBounded (interval L) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨L, fun x hx ↦ ?_⟩
  have he : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs]
    rw [Real.sqrt_sq_eq_abs, abs_abs]
  rw [he, abs_of_pos hx.1]
  exact hx.2.le

theorem nonempty_interval (hL : 0 < L) : (interval L).Nonempty :=
  ⟨EuclideanSpace.single 0 (L / 2), by simpa [interval] using hL⟩

/-- The boundary of the interval is contained in its two ends. -/
theorem eq_zero_or_eq_of_mem_frontier (hL : 0 < L) {x : ℝ^1} (hx : x ∈ frontier (interval L)) :
    x 0 = 0 ∨ x 0 = L := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.frontier_preimage_subset
    (Ioo 0 L) hx
  simpa [frontier_Ioo hL] using h

/-- An integral over the interval in `ℝ^1` of a function of the coordinate is the integral over
`(0, L)`. -/
theorem setIntegral_interval (hL : 0 ≤ L) (f : ℝ → ℝ) :
    ∫ x in interval L, f (x 0) = ∫ s in (0 : ℝ)..L, f s := by
  have h := PDE.Analysis.Evolution.measurePreserving_equivOfUnique_symm.setIntegral_preimage_emb
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toHomeomorph.measurableEmbedding
    (fun x : ℝ^1 ↦ f (x 0)) (interval L)
  have hpre : (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm ⁻¹' interval L = Ioo 0 L := by
    ext s
    simp [interval]
  rw [intervalIntegral.integral_of_le hL, integral_Ioc_eq_integral_Ioo, ← h, hpre]
  simp

theorem sin_nonneg_of_mem_interval (hL : 0 < L) {x : ℝ^1} (hx : x ∈ interval L) :
    0 ≤ sin (π * x 0 / L) := by
  apply sin_nonneg_of_nonneg_of_le_pi (div_nonneg (mul_nonneg pi_pos.le hx.1.le) hL.le)
  rw [div_le_iff₀ hL]
  exact mul_le_mul_of_nonneg_left hx.2.le pi_pos.le

theorem contDiff_eigenfunction : ContDiff ℝ 2 (eigenfunction L) := by
  have hx : ContDiff ℝ 2 fun x : ℝ^1 ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  unfold eigenfunction
  fun_prop

theorem laplacian_eigenfunction (hL : L ≠ 0) (x : ℝ^1) :
    laplacian (eigenfunction L) x = -(π / L) ^ 2 * eigenfunction L x := by
  unfold eigenfunction
  cas

theorem eigenfunction_eq_zero_of_mem_frontier (hL : 0 < L) {x : ℝ^1}
    (hx : x ∈ frontier (interval L)) : eigenfunction L x = 0 := by
  rcases eq_zero_or_eq_of_mem_frontier hL hx with h | h
  · rw [eigenfunction, h, mul_zero, zero_div, sin_zero, mul_zero]
  · rw [eigenfunction, h, mul_div_cancel_right₀ _ hL.ne', sin_pi, mul_zero]

theorem integral_eigenfunction (hL : 0 < L) : ∫ x in interval L, eigenfunction L x = 1 := by
  have h : ∫ s in (0 : ℝ)..L, π / (2 * L) * sin (π * s / L) = (1 - cos (π * L / L)) / 2 := by
    cas using [hL.ne']
  have hs := setIntegral_interval hL.le fun s ↦ π / (2 * L) * sin (π * s / L)
  unfold eigenfunction
  rw [hs, h, mul_div_cancel_right₀ _ hL.ne', cos_pi]
  norm_num

/-- The moment of the sine datum `A sin (π x / L)` against the eigenfunction is `A π / 4`. -/
theorem integral_eigenfunction_mul_sine (hL : 0 < L) (A : ℝ) :
    ∫ x in interval L, eigenfunction L x * (A * sin (π * x 0 / L)) = A * π / 4 := by
  have h : ∫ s in (0 : ℝ)..L, π / (2 * L) * sin (π * s / L) * (A * sin (π * s / L)) =
      A * π / 4 - A * sin (π * L / L) * cos (π * L / L) / 4 := by
    cas using [hL.ne']
  have hs := setIntegral_interval hL.le
    fun s ↦ π / (2 * L) * sin (π * s / L) * (A * sin (π * s / L))
  unfold eigenfunction
  rw [hs, h, mul_div_cancel_right₀ _ hL.ne', sin_pi]
  ring

/-- **Blowup on an interval.** On `(0, L)`, a datum `g ≥ 0` whose moment against the first
Dirichlet eigenfunction exceeds its eigenvalue `(π / L)²` has no global solution of
`u_t - u_xx = u²` with zero boundary values. -/
theorem blowup (hL : 0 < L) (hg : ∀ x ∈ interval L, 0 ≤ g x)
    (hlarge : (π / L) ^ 2 < ∫ x in interval L, eigenfunction L x * g x) :
    ¬ ∀ T > 0, ∃ u, IsInteriorDirichletSquareSolution (interval L) T g u :=
  HeatEquation.Nonlinear.not_global_interior_square_solution isOpen_interval
    (nonempty_interval hL) isBounded_interval contDiff_eigenfunction.contDiffOn
    contDiff_eigenfunction.continuous.continuousOn
    (fun _ hx ↦ eigenfunction_eq_zero_of_mem_frontier hL hx)
    (fun _ hx ↦ mul_nonneg (by positivity) (sin_nonneg_of_mem_interval hL hx))
    (integral_eigenfunction hL) (fun x _ ↦ laplacian_eigenfunction hL.ne' x) (by positivity) hg
    hlarge

/-- **Blowup from sine data, for a ratio `κ`.** Let `κ ≥ 0` be a ratio for which, on every
interval `(0, L)`, a datum `g ≥ 0` whose moment against the first Dirichlet eigenfunction exceeds
`κ (π / L)²` has no global solution of `u_t - u_xx = u²` with zero boundary values. Then on every
interval `(0, L)` the datum `A sin (π x / L)` has no global solution once `A L² > 4 π κ`: its
moment is `A π / 4` (`integral_eigenfunction_mul_sine`), which exceeds `κ (π / L)²` exactly then.
`blowup` gives the ratio `1`, and `sine_blowup` is this theorem there. -/
theorem sine_blowup_of_ratio {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ {L : ℝ} {g : ℝ^1 → ℝ}, 0 < L → (∀ x ∈ interval L, 0 ≤ g x) →
      κ * (π / L) ^ 2 < ∫ x in interval L, eigenfunction L x * g x →
      ¬ ∀ T > 0, ∃ u, IsInteriorDirichletSquareSolution (interval L) T g u)
    (hL : 0 < L) (hA : 4 * π * κ / L ^ 2 < A) :
    ¬ ∀ T > 0, ∃ u,
      IsInteriorDirichletSquareSolution (interval L) T (fun x ↦ A * sin (π * x 0 / L)) u := by
  have hA0 : 0 < A := lt_of_le_of_lt (div_nonneg (mul_nonneg (by positivity) hκ) (sq_nonneg L)) hA
  refine h hL (fun x hx ↦ mul_nonneg hA0.le (sin_nonneg_of_mem_interval hL hx)) ?_
  rw [integral_eigenfunction_mul_sine hL]
  calc κ * (π / L) ^ 2 = π / 4 * (4 * π * κ / L ^ 2) := by ring
    _ < π / 4 * A := by gcongr
    _ = A * π / 4 := by ring

/-- **Blowup from sine data.** On `(0, L)` the datum `A sin (π x / L)` has no global solution of
`u_t - u_xx = u²` with zero boundary values when `A > 4 π / L²`. This is `sine_blowup_of_ratio`
at the ratio `1` of `blowup`. -/
theorem sine_blowup (hL : 0 < L) (hA : 4 * π / L ^ 2 < A) :
    ¬ ∀ T > 0, ∃ u,
      IsInteriorDirichletSquareSolution (interval L) T (fun x ↦ A * sin (π * x 0 / L)) u :=
  sine_blowup_of_ratio zero_le_one (fun hL hg h ↦ blowup hL hg (by simpa only [one_mul] using h))
    hL (by simpa only [mul_one] using hA)

/-- On `(0, π)` the datum `13 / 10 sin x` has no global solution of `u_t - u_xx = u²` with zero
boundary values. The threshold `4 / π ≈ 1.2732` is below `13 / 10`, by `interval`. -/
theorem sine_blowup_pi :
    ¬ ∀ T > 0, ∃ u,
      IsInteriorDirichletSquareSolution (interval π) T (fun x ↦ 13 / 10 * sin (x 0)) u := by
  have hthreshold : 4 * π / π ^ 2 < 13 / 10 := by
    have := pi_gt_d6
    have := pi_lt_d6
    interval
  simpa only [mul_div_cancel_left₀ _ pi_ne_zero] using sine_blowup pi_pos hthreshold

/-- **Lifespan on an interval.** On `(0, L)`, a solution of `u_t - u_xx = u²` on `[0, T]` with
zero boundary values from a datum `g ≥ 0` whose moment `η₀` against the first Dirichlet
eigenfunction exceeds its eigenvalue `λ = (π / L)²` has `T ≤ λ⁻¹ log (η₀ / (η₀ - λ))`. -/
theorem lifespan_le (hL : 0 < L) (hg : ∀ x ∈ interval L, 0 ≤ g x)
    (hlarge : (π / L) ^ 2 < ∫ x in interval L, eigenfunction L x * g x)
    {T : ℝ} {u : ℝ → ℝ^1 → ℝ} (hu : IsInteriorDirichletSquareSolution (interval L) T g u) :
    T ≤ ((π / L) ^ 2)⁻¹ * log ((∫ x in interval L, eigenfunction L x * g x) /
      ((∫ x in interval L, eigenfunction L x * g x) - (π / L) ^ 2)) :=
  hu.lifespan_le isOpen_interval (nonempty_interval hL) isBounded_interval
    contDiff_eigenfunction.contDiffOn contDiff_eigenfunction.continuous.continuousOn
    (fun _ hx ↦ eigenfunction_eq_zero_of_mem_frontier hL hx)
    (fun _ hx ↦ mul_nonneg (by positivity) (sin_nonneg_of_mem_interval hL hx))
    (integral_eigenfunction hL) (fun x _ ↦ laplacian_eigenfunction hL.ne' x) (by positivity) hg
    hlarge

/-- On `(0, π)` a solution of `u_t - u_xx = u²` with zero boundary values from `4 sin x` lives
at most `log (π / (π - 1)) < 0.3832`. Here `λ = 1` and the moment of the datum is `π`. -/
theorem sine_lifespan_le_pi {T : ℝ} {u : ℝ → ℝ^1 → ℝ}
    (hu : IsInteriorDirichletSquareSolution (interval π) T (fun x ↦ 4 * sin (x 0)) u) :
    T ≤ log (π / (π - 1)) ∧ log (π / (π - 1)) < 0.3832 := by
  have hsine : (fun x : ℝ^1 ↦ 4 * sin (x 0)) = fun x ↦ 4 * sin (π * x 0 / π) := by
    funext x
    rw [mul_div_cancel_left₀ _ pi_ne_zero]
  have hmoment : ∫ x in interval π, eigenfunction π x * (4 * sin (π * x 0 / π)) = π := by
    rw [integral_eigenfunction_mul_sine pi_pos]
    ring
  have hlambda : (π / π) ^ 2 = 1 := by rw [div_self pi_ne_zero, one_pow]
  rw [hsine] at hu
  have h := lifespan_le pi_pos
    (fun x hx ↦ mul_nonneg (by norm_num) (sin_nonneg_of_mem_interval pi_pos hx))
    (by rw [hmoment, hlambda]; linarith [pi_gt_three]) hu
  rw [hmoment, hlambda, inv_one, one_mul] at h
  refine ⟨h, ?_⟩
  have := pi_gt_d6
  have := pi_lt_d6
  interval

/-! ### Kaplan's bound is monotone -/

/-- **Kaplan's bound grows with the eigenvalue and decreases with the moment.** For
`0 < a ≤ b < c ≤ d`, `a⁻¹ log (d / (d - a)) ≤ b⁻¹ log (c / (c - b))`. With the eigenvalue `a` and
the moment `d` of a datum, the left side is the bound of `Heat.lifespan_le`, so an upper bound `b`
of the eigenvalue and a lower bound `c > b` of the moment give a bound of the lifespan. For the
moment, `d / (d - a) ≤ c / (c - a)`. For the eigenvalue, the concavity of the logarithm between
`c - b` and `c`, at the weight `a / b`, gives `log (c / (c - a)) ≤ (a / b) log (c / (c - b))`. -/
theorem inv_mul_log_div_sub_le {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b < c)
    (hcd : c ≤ d) : a⁻¹ * log (d / (d - a)) ≤ b⁻¹ * log (c / (c - b)) := by
  have hb : 0 < b := ha.trans_le hab
  have hb0 : b ≠ 0 := hb.ne'
  have hc : 0 < c := hb.trans hbc
  have hca : 0 < c - a := by linarith
  have hcb : 0 < c - b := by linarith
  have hda : 0 < d - a := by linarith
  have hmoment : log (d / (d - a)) ≤ log (c / (c - a)) := by
    refine log_le_log (div_pos (by linarith) hda) ?_
    rw [div_le_div_iff₀ hda hca]
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 hcd)]
  have hconcave := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 hc) (mem_Ioi.2 hcb)
    (sub_nonneg.2 ((div_le_one hb).2 hab)) (div_nonneg ha.le hb.le) (sub_add_cancel 1 (a / b))
  have hmid : (1 - a / b) • c + (a / b) • (c - b) = c - a := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hmid] at hconcave
  simp only [smul_eq_mul] at hconcave
  have heigen : log (c / (c - a)) ≤ a / b * log (c / (c - b)) := by
    rw [log_div hc.ne' hca.ne', log_div hc.ne' hcb.ne']
    linarith
  calc a⁻¹ * log (d / (d - a)) ≤ a⁻¹ * log (c / (c - a)) :=
        mul_le_mul_of_nonneg_left hmoment (inv_nonneg.2 ha.le)
    _ ≤ a⁻¹ * (a / b * log (c / (c - b))) :=
        mul_le_mul_of_nonneg_left heigen (inv_nonneg.2 ha.le)
    _ = b⁻¹ * log (c / (c - b)) := by
        rw [← mul_assoc, div_eq_mul_inv a b, inv_mul_cancel_left₀ ha.ne']

end Heat
