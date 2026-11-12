/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.Mean.Localization.L2Scaling
import Mathlib.Analysis.Calculus.ContDiff.Operations
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import PDE.Analysis.MeasureTheory.LpNorm

/-!
# L² norms under the physical dilation

The physical dilation is `scale ℓ f (x) = ℓ·f(x/ℓ)`. In three dimensions the substitution `x ↦ x/ℓ`
multiplies squared L² norms by `ℓ³`, and each spatial derivative contributes a factor `ℓ⁻¹`. So the
`n`th derivative of `scale ℓ f` has L² norm `ℓ·ℓ^{3/2}·ℓ⁻ⁿ` times that of `f`, which is at most
`ℓ⁻ⁿ` times it when `ℓ ≤ 1`. These norms are Bochner L² norms of Banach-valued fields.

## Main definitions

* `scale`: the physical dilation `x ↦ ℓ·f(x/ℓ)`

## Main results

* `lpNorm_sq_integral`: the squared L² norm is the integral `∫ ‖f‖²`
* `lpNorm_inv_dilation_sq`: `‖f(·/ℓ)‖²_{L²} = ℓ³‖f‖²_{L²}` for `ℓ > 0`
* `lpNorm_inv_dilation`: `‖f(·/ℓ)‖_{L²} = √(ℓ³)·‖f‖_{L²}` for `ℓ > 0`
* `scale_contDiff`: the dilation of a smooth field is smooth
* `iteratedFDeriv_scale`: `Dⁿ(scale ℓ f)(x) = ℓ·ℓ⁻ⁿ·Dⁿf(x/ℓ)`
* `scale_jet_memLp`: if `Dⁿf` is in `L²`, so is `Dⁿ(scale ℓ f)`
* `lpNorm_scale_jet`: `‖Dⁿ(scale ℓ f)‖_{L²} = ℓ·√(ℓ³)·ℓ⁻ⁿ·‖Dⁿf‖_{L²}`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.8 and 3.9.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6, 11, 12 and 13.2.
-/

public section

noncomputable section


open scoped ContDiff

namespace Euler.PhysicalL2Scaling

open MeasureTheory EulerMeanHarmonic

variable {V : Type*} [NormedAddCommGroup V]

/-- The squared L² norm is the integral `∫ ‖f‖²`. -/
private theorem lpNorm_sq_integral (f : ℝ^3 → V) (hf : MemLp f 2 volume) :
    (lpNorm f 2 volume)^2 = ∫ x, ‖f x‖^2 := by
  have hn : ‖hf.toLp f‖ = lpNorm f 2 volume := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
  rw [← hn, Lp.norm_sq_eq_integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- `‖f(·/ℓ)‖²_{L²} = ℓ³‖f‖²_{L²}` for `ℓ > 0`. -/
private theorem lpNorm_inv_dilation_sq (f : ℝ^3 → V) (hf : MemLp f 2 volume)
    (ell : ℝ) (hell : 0 < ell) :
    lpNorm (fun x ↦ f (ell⁻¹ • x)) 2 volume ^ 2 = ell^3 * lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_sq_integral _ (memLp_dilation f hf ell⁻¹ (inv_ne_zero hell.ne')),
    lpNorm_sq_integral f hf]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x ↦ ‖f x‖^2) hell.le]
  simp [smul_eq_mul]

/-- `‖f(·/ℓ)‖_{L²} = √(ℓ³)·‖f‖_{L²}` for `ℓ > 0`. -/
private theorem lpNorm_inv_dilation (f : ℝ^3 → V) (hf : MemLp f 2 volume)
    (ell : ℝ) (hell : 0 < ell) :
    lpNorm (fun x ↦ f (ell⁻¹ • x)) 2 volume = Real.sqrt (ell^3)*lpNorm f 2 volume := by
  have he := lpNorm_inv_dilation_sq f hf ell hell
  have hs : (Real.sqrt (ell^3))^2 = ell^3 := Real.sq_sqrt (pow_nonneg hell.le 3)
  have hleft := lpNorm_nonneg (f := fun x ↦ f (ell⁻¹ • x)) (p := 2) (μ := volume)
  have hright : 0 ≤ Real.sqrt (ell^3)*lpNorm f 2 volume :=
    mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
  nlinarith [sq_nonneg (lpNorm f 2 volume)]

variable [NormedSpace ℝ V]

/-- The physical dilation `x ↦ ℓ·f(x/ℓ)`. -/
@[expose] def scale (ell : ℝ) (f : ℝ^3 → V) : ℝ^3 → V := fun x ↦ ell • f (ell⁻¹ • x)

/-- The dilation of a smooth field is smooth. -/
theorem scale_contDiff (ell : ℝ) (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scale ell f) :=
  (hf.comp (contDiff_id.const_smul ell⁻¹)).const_smul ell

/-- `Dⁿ(scale ℓ f)(x) = ℓ·ℓ⁻ⁿ·Dⁿf(x/ℓ)`. -/
theorem iteratedFDeriv_scale (ell : ℝ) (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : ℝ^3) :
    iteratedFDeriv ℝ n (scale ell f) x =
      (ell*(ell⁻¹)^n) • iteratedFDeriv ℝ n f (ell⁻¹ • x) := by
  have hc : ContDiff ℝ n (fun y : ℝ^3 ↦ f (ell⁻¹ • y)) :=
    (hf.comp (contDiff_id.const_smul ell⁻¹)).of_le (by simp)
  change iteratedFDeriv ℝ n (fun y ↦ ell • f (ell⁻¹ • y)) x = _
  rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt,
    iteratedFDeriv_comp_const_smul ell⁻¹ (hf.of_le (by simp)), smul_smul]

/-- If `Dⁿf` is in `L²`, so is `Dⁿ(scale ℓ f)`. -/
theorem scale_jet_memLp (ell : ℝ) (hell : 0 < ell) (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (hn : MemLp (iteratedFDeriv ℝ n f) 2 volume) :
    MemLp (iteratedFDeriv ℝ n (scale ell f)) 2 volume := by
  have he : iteratedFDeriv ℝ n (scale ell f) =
      fun x ↦ (ell*(ell⁻¹)^n) • iteratedFDeriv ℝ n f (ell⁻¹ • x) :=
    funext (iteratedFDeriv_scale ell f hf n)
  rw [he]
  exact (memLp_dilation _ hn ell⁻¹ (inv_ne_zero hell.ne')).const_smul (ell*(ell⁻¹)^n)

/-- `‖Dⁿ(scale ℓ f)‖_{L²} = ℓ·√(ℓ³)·ℓ⁻ⁿ·‖Dⁿf‖_{L²}`. -/
private theorem lpNorm_scale_jet (ell : ℝ) (hell : 0 < ell) (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (hn : MemLp (iteratedFDeriv ℝ n f) 2 volume) :
    lpNorm (iteratedFDeriv ℝ n (scale ell f)) 2 volume =
      (ell*Real.sqrt (ell^3)*(ell⁻¹)^n)*lpNorm (iteratedFDeriv ℝ n f) 2 volume := by
  have he : iteratedFDeriv ℝ n (scale ell f) =
      (ell*(ell⁻¹)^n) • (fun x ↦ iteratedFDeriv ℝ n f (ell⁻¹ • x)) :=
    funext (iteratedFDeriv_scale ell f hf n)
  rw [he, lpNorm_const_smul]
  change ‖ell*(ell⁻¹)^n‖*lpNorm (fun x ↦ iteratedFDeriv ℝ n f (ell⁻¹ • x)) 2 volume = _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hell.le (pow_nonneg (inv_nonneg.mpr hell.le) n))]
  rw [lpNorm_inv_dilation _ hn ell hell]
  ring

/-- For `0 < ℓ ≤ 1`, `‖Dⁿ(scale ℓ f)‖_{L²} ≤ ℓ⁻ⁿ‖Dⁿf‖_{L²}`. -/
theorem lpNorm_scale_jet_le (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (hn : MemLp (iteratedFDeriv ℝ n f) 2 volume) :
    lpNorm (iteratedFDeriv ℝ n (scale ell f)) 2 volume ≤
      (ell⁻¹)^n*lpNorm (iteratedFDeriv ℝ n f) 2 volume := by
  rw [lpNorm_scale_jet ell hell f hf n hn]
  have hp : ell^3 ≤ (1 : ℝ) := pow_le_one₀ hell.le hell1
  have hs : Real.sqrt (ell^3) ≤ 1 := (Real.sqrt_le_one).mpr hp
  have hfac : ell*Real.sqrt (ell^3) ≤ 1 := by nlinarith
  exact mul_le_mul_of_nonneg_right
    (by cas)
    lpNorm_nonneg

end Euler.PhysicalL2Scaling
