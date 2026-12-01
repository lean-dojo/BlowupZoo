/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolDefs

/-!
# Directional derivatives and integration by parts for functions that decay

We integrate by parts over all of `ℝ³` for smooth functions that decay but do not have compact
support, and bound directional derivatives along coordinate directions by Fréchet derivatives.
`Breakdown.FundSol.Internal.integral_mul_dirDeriv` says `∫ f ∂ᵥg = -∫ ∂ᵥf g` for smooth `f` and `g`
when `∂ᵥf g`, `f ∂ᵥg` and `f g` are integrable. By
`Breakdown.FundSol.Internal.integrable_mul_of_decay` a product of continuous functions bounded by
`C (1 + |x|)^(-p)` and `D (1 + |x|)^(-q)` is integrable when `p + q ≥ 4`, and
`NavierStokes.Unforced.Uniqueness.FundSolEnergy` uses both.

## Motivation

The `L²` identity for the second derivatives of a Newtonian potential is an integration by
parts over all of `ℝ³` for functions that are not compactly supported
(question `unforced`). This module collects the calculus that this needs, for the
uniqueness step of the chain `space`.

## The idea

The directional derivative `dirDeriv v f` is the Fréchet derivative of `f` applied to `v`.
For a smooth function, iterated directional derivatives along unit vectors are bounded by
the norms of the iterated Fréchet derivatives, they commute, and two of them along
coordinate directions give the second partial derivative. A continuous function bounded by
`C (1 + |x|)^(-m)` with `m ≥ 4` is integrable on `ℝ³`, and so is a product of two functions
whose decay exponents add up to at least four. Integration by parts holds as soon as the
three products that occur are integrable.

## Main results

* **general lemma** `Breakdown.FundSol.Internal.abs_dirDeriv_le`,
  `Breakdown.FundSol.Internal.abs_dirDeriv_two_le`,
  `Breakdown.FundSol.Internal.abs_dirDeriv_three_le`: one, two and three directional
  derivatives along unit vectors are bounded by the first, second and third derivative.
* **general lemma** `Breakdown.FundSol.Internal.integral_mul_dirDeriv`:
  `∫ f ∂ᵥg = -∫ ∂ᵥf g` for smooth `f`, `g` when `∂ᵥf g`, `f ∂ᵥg` and `f g` are integrable.
* **general lemma** `Breakdown.FundSol.Internal.integrable_of_abs_le_decay`,
  `Breakdown.FundSol.Internal.integrable_mul_of_decay`: the two integrability criteria.

And eight further lemmas.

## Relations

The module uses only the definitions of `NavierStokes.Unforced.Uniqueness.FundSolDefs`.
`NavierStokes.Unforced.Uniqueness.FundSolEnergy` uses most of it;
`NavierStokes.Unforced.CertTorus.TruncatedNewton`,
`NavierStokes.Unforced.FracCert.DecayPressureDiv` and
`NavierStokes.Unforced.FracCert.DecayPressureVanish` reuse single lemmas.

The module uses the shared lemmas `Breakdown.dirDeriv` of `NavierStokes.Unforced.Space.Calculus`.

The module uses the shared lemmas `Breakdown.dirDeriv_dirDeriv_comm` of
`NavierStokes.Unforced.Space.Calculus`, and `Breakdown.FundSol.secondPartial_eq_dirDeriv` of
`NavierStokes.Unforced.Uniqueness.FundSolDefs`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FundSol.Internal

theorem norm_iteratedFDeriv_dirDeriv_le {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (v : Space)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (dirDeriv v f) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have h := norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ f) (c := v) (x := x) (n := n)
    (contDiff_fderiv_of_smooth hf).contDiffAt (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h

theorem norm_iteratedFDeriv_dirDeriv_unit_le {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (dirDeriv (unitVector i) f) x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  simpa [norm_unitVector] using norm_iteratedFDeriv_dirDeriv_le hf (unitVector i) n x

theorem abs_dirDeriv_le {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (a : Fin 3) (x : Space) :
    |dirDeriv (unitVector a) f x| ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  have h := norm_iteratedFDeriv_dirDeriv_unit_le hf a 0 x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h

theorem abs_dirDeriv_two_le {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Fin 3) (x : Space) :
    |dirDeriv (unitVector a) (dirDeriv (unitVector b) f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ :=
  (abs_dirDeriv_le (contDiff_dirDeriv hf _) a x).trans
    (norm_iteratedFDeriv_dirDeriv_unit_le hf b 1 x)

theorem abs_dirDeriv_three_le {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (a b c : Fin 3) (x : Space) :
    |dirDeriv (unitVector a) (dirDeriv (unitVector b) (dirDeriv (unitVector c) f)) x| ≤
      ‖iteratedFDeriv ℝ 3 f x‖ :=
  ((abs_dirDeriv_two_le (contDiff_dirDeriv hf _) a b x).trans
    (norm_iteratedFDeriv_dirDeriv_unit_le hf c 2 x))

/-- `∫ f ∂ᵥg = -∫ ∂ᵥf g` for smooth `f`, `g` when `∂ᵥf g`, `f ∂ᵥg` and `f g` are integrable. -/
theorem integral_mul_dirDeriv {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : Space) (h1 : Integrable (fun x => dirDeriv v f x * g x))
    (h2 : Integrable (fun x => f x * dirDeriv v g x)) (h3 : Integrable (fun x => f x * g x)) :
    ∫ x, f x * dirDeriv v g x = - ∫ x, dirDeriv v f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => differentiable_of_contDiff_infty hf x) (fun x _ => differentiable_of_contDiff_infty hg x)

theorem inv_one_add_norm_pow_le (x : Space) {m : ℕ} (hm : 4 ≤ m) :
    (1 + ‖x‖)⁻¹ ^ m ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := by
  have h0 : 0 < 1 + ‖x‖ := by positivity
  have h1 : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])
  rw [Real.rpow_neg h0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← inv_pow]
  exact pow_le_pow_of_le_one (by positivity) h1 hm

theorem integrable_of_abs_le_decay {F : Space → ℝ} (hF : Continuous F) {C : ℝ} {m : ℕ}
    (hm : 4 ≤ m) (hb : ∀ x, |F x| ≤ C * (1 + ‖x‖)⁻¹ ^ m) : Integrable F := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hb 0)
  have hi : Integrable (fun x : Space => (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  refine (hi.const_mul C).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (hb x).trans (mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le x hm) hC)

theorem integrable_mul_of_decay {F G : Space → ℝ} (hF : Continuous F) (hG : Continuous G)
    {C D : ℝ} {p q : ℕ} (hpq : 4 ≤ p + q) (hFb : ∀ x, |F x| ≤ C * (1 + ‖x‖)⁻¹ ^ p)
    (hGb : ∀ x, |G x| ≤ D * (1 + ‖x‖)⁻¹ ^ q) : Integrable (fun x => F x * G x) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hFb 0)
  refine integrable_of_abs_le_decay (hF.mul hG) (C := C * D) hpq fun x => ?_
  rw [abs_mul, pow_add]
  calc |F x| * |G x| ≤ (C * (1 + ‖x‖)⁻¹ ^ p) * (D * (1 + ‖x‖)⁻¹ ^ q) :=
        mul_le_mul (hFb x) (hGb x) (abs_nonneg _) (by positivity)
    _ = C * D * ((1 + ‖x‖)⁻¹ ^ p * (1 + ‖x‖)⁻¹ ^ q) := by ring

end Breakdown.FundSol.Internal
