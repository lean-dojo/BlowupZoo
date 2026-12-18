/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import PDE.FDeriv.PartialDeriv.WithinExtension

public import EulerBlowup.Layer.Phase

/-!
# Nonlinear part of a polynomial phase

For a polynomial `G` of degree `M` whose non-constant coefficients are at most `A`, the part of `G`
beyond its first-order Taylor polynomial is small on the ball of radius `2 ℓ'`: its `C^j` norms are
at most a constant times `A ℓ' ^ (2 - j)`, and its gradient moves by at most a constant times `A ℓ'`
(`phaseHyp_nonlin_of_polyJet`). This supplies the nonlinear clause of the phase hypotheses on the
ring.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup
open BoussinesqBlowup.Layer

/-- For a degree `M` polynomial `G` with all coefficients of degree at least 1 bounded by `A` and
`0 < ℓ' ≤ 1`, the remainder `G - T₁G` after the first-order Taylor polynomial has `C^j` norm on the
ball of radius `2 ℓ'` at most an explicit constant in `M` times `A ℓ' ^ max (2 - j) 0` for
`j ≤ M + 2`, and `‖DG(x) - DG(0)‖` is at most twice that constant times `A ℓ'` on the same ball. -/
theorem phaseHyp_nonlin_of_polyJet (M : ℕ) (G : Analysis.Poly M) (A ℓ' : ℝ) (hA0 : 0 ≤ A)
    (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1)
    (hcoef : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ A) :
    (∀ j ≤ M + 2, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
        (fun x ↦ Analysis.Poly.eval G x - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) x) ≤
          ENNReal.ofReal
            ((((M : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M)) * A *
              ℓ' ^ (max (2 - j) 0))) ∧
    (∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'),
        ‖fderiv ℝ (Analysis.Poly.eval G) x - fderiv ℝ (Analysis.Poly.eval G) 0‖ ≤
          2 * (((M : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M)) *
            A * ℓ') := by
  set K0 : ℝ := ((M : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M)
    with hK0
  set c : Analysis.Idx M → ℝ := fun ij ↦ if (ij.val.1 : ℕ) + ij.val.2 ≤ 1 then 0 else
      G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))
  have hRf : (fun x ↦ Analysis.Poly.eval G x - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) x) =
      fun x ↦ ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 x := by
    funext x
    exact Layer.poly_eval_sub_taylorTrunc_one G x
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 x) :=
    ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  have hpt : ∀ (p q : ℕ), p + q ≤ M + 2 → ∀ x : R2, ‖x‖ ≤ 2 * ℓ' →
      |Analysis.mixedPartial p q (fun y ↦ ∑ ij : Analysis.Idx M,
          c ij * Analysis.monom ij.val.1 ij.val.2 y) x| ≤
        K0 * A * ℓ' ^ (max (2 - (p + q)) 0) := by
    intro p q hpq x hx
    have := abs_mixedPartial_beyond_linear_le G A ℓ' hA0 hℓ hℓ1 hcoef p q x hx
    rw [hK0]
    calc _ ≤ _ := this
      _ = _ := by ring
  constructor
  · intro j hj
    rw [hRf]
    apply Analysis.cnormOn_le_of_forall
    intro w hw x hx
    have hxn : ‖x‖ ≤ 2 * ℓ' := by
      have : dist x 0 < 2 * ℓ' := hx
      rw [dist_zero_right] at this
      exact this.le
    have hk : ContDiff ℝ (w.length : ℕ) (fun y ↦
        ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y) :=
      hsmooth.of_le (by exact_mod_cast le_top)
    rw [Analysis.iterPartial_eq_mixedPartial hk w le_rfl]
    have hcnt := PDE.count_zero_add_count_one w
    refine (hpt (w.count 0) (w.count 1) (by omega) x hxn).trans ?_
    have hexp : ℓ' ^ (max (2 - (w.count 0 + w.count 1)) 0) ≤ ℓ' ^ (max (2 - j) 0) :=
      pow_le_pow_of_le_one hℓ.le hℓ1 (by omega)
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  · intro x hx
    have hxn : ‖x‖ ≤ 2 * ℓ' := by
      have : dist x 0 < 2 * ℓ' := hx
      rw [dist_zero_right] at this
      exact this.le
    change ‖fderiv ℝ (Analysis.Poly.eval G) x - fderiv ℝ (Analysis.Poly.eval G) 0‖ ≤ _
    have hD : Differentiable ℝ (Analysis.Poly.eval G) := Analysis.R10_propagator_aux1 G
    have hDT : Differentiable ℝ (Analysis.taylorTrunc 1 (Analysis.Poly.eval G)) := by
      rw [Analysis.taylorTrunc_eq_sum_monom]
      exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
        (Analysis.monom_differentiable _ _).const_mul _
    have hRf' : (fun y ↦ Analysis.Poly.eval G y - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) y) =
        fun y ↦ ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y := by omega
    have hsub : fderiv ℝ (Analysis.Poly.eval G) x - fderiv ℝ (Analysis.Poly.eval G) 0 =
        fderiv ℝ (fun y ↦ ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y) x := by
      rw [← hRf', fderiv_fun_sub (hD x) (hDT x), Layer.fderiv_taylorTrunc_one_poly G x]
    rw [hsub]
    refine (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans ?_
    have h0 := hpt 1 0 (by omega) x hxn
    have h1 := hpt 0 1 (by omega) x hxn
    have e0 : fderiv ℝ (fun y ↦ ∑ ij : Analysis.Idx M,
        c ij * Analysis.monom ij.val.1 ij.val.2 y) x (e 0) =
        Analysis.mixedPartial 1 0 (fun y ↦
          ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y) x := rfl
    have e1 : fderiv ℝ (fun y ↦ ∑ ij : Analysis.Idx M,
        c ij * Analysis.monom ij.val.1 ij.val.2 y) x (e 1) =
        Analysis.mixedPartial 0 1 (fun y ↦
          ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y) x := rfl
    rw [e0, e1]
    have hmax : max (2 - (1 + 0)) 0 = 1 := by norm_num
    have hmax' : max (2 - (0 + 1)) 0 = 1 := by norm_num
    rw [hmax, pow_one] at h0
    rw [hmax', pow_one] at h1
    calc _ ≤ K0 * A * ℓ' + K0 * A * ℓ' := add_le_add h0 h1
      _ = 2 * K0 * A * ℓ' := by ring

end EulerBlowup.Ring.Layer
