/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveStatement
public import PDE.Analysis.Complex.Exponential
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Fourier.Series

/-!
# Fourier modes in time and angle of a finite sum of waves

Each key of a field given by shape data contributes one wave `Re(e^{i(2π ν₁ τ + ν₂ φ)} w)` with
integer frequency `ν` and complex amplitude `w`. `Breakdown.modeAverage_of_waveSum` computes the
Fourier modes of a finite sum of such waves: the mode `ξ` is the sum of `w/2` over the terms with
`ν = ξ` plus `conj(w)/2` over those with `ν = -ξ`. `Breakdown.modeVel_of_waveSum`,
`Breakdown.modeGrad_of_waveSum` and `Breakdown.modeSecondDeriv_of_waveSum` give the same formula for
the modes of fields of vectors, linear maps and bilinear maps on space.
`NavierStokes.Unforced.CertCell.ShapeFieldExpandGrad` and
`NavierStokes.Unforced.CertCell.ShapeFieldExpansion` use them.

## Motivation

The cell layer needs the model profile, its gradient and its second derivative to be finite
sums of their Fourier modes in time and in the angle about the axis. For a field given by
shape data, each key contributes one wave. This module computes the modes of a finite sum of
waves. It serves the shape step of the cell layer (question `unforced`), namely the harmonic
expansion of the given field.

## The idea

For a real function `f(τ, φ)`, the mode `ξ = (m, l)` is
`(1 / 2π) ∫₀¹ ∫₀^{2π} e^{-i(2π m τ + l φ)} f(τ, φ) dφ dτ` (`modeAverage`). Let `f` be a finite
sum of terms `Re(e^{i(2π ν₁ τ + ν₂ φ)} w)` with integer frequencies `ν = (ν₁, ν₂)` and complex
amplitudes `w`. Each real part is half the wave plus half its conjugate, which is a wave of
frequency `-ν` and amplitude `conj w`. The integral of `e^{i(2π m τ + l φ)}` over a period in
both variables is `2π` if `m = l = 0` and `0` otherwise. So the mode `ξ` collects `w / 2` from
the terms with `ν = ξ` and `conj(w) / 2` from the terms with `ν = -ξ`. The modes of a field
on space (`modeVel`, `modeGrad`, `modeSecondDeriv`) are such averages of the field moved by
the time shift `τ` and the rotation by `φ`, so the same formula holds for them.

## Main results

* **general lemma** `Breakdown.modeAverage_of_waveSum`: if `f τ φ b` equals the sum over `a ∈ s` of
  `Re(e^{i(2π (ν a).1 τ + (ν a).2 φ)} w a)` for all `τ`, `φ`, then `modeAverage ξ f b` is the
  sum over `a ∈ s` of `w a / 2` if `ξ = ν a`, plus `conj(w a) / 2` if `ξ = -ν a`.
* **all** `Breakdown.modeVel_of_waveSum`: the same formula for `modeVel ξ v σ y`, when each
  component of the rotated and shifted field `axialRot (-φ) (v (σ + τ) (axialRot φ y))` is
  such a sum of waves.
* **all** `Breakdown.modeGrad_of_waveSum`: the same for `modeGrad ξ G σ y` of a field `G` of
  linear maps, with the direction rotated as well.
* **all** `Breakdown.modeSecondDeriv_of_waveSum`: the same for `modeSecondDeriv ξ H σ y` of a
  field `H` of bilinear maps.

The 7 private lemmas are the two integrals of an exponential over a period, the integral of a
finite sum of waves, and the splitting of a real part into two waves.

## Relations

The modes are defined in `NavierStokes.Unforced.Cert.CoerciveStatement`. The lemmas are used
by `NavierStokes.Unforced.CertCell.ShapeFieldExpandGrad` (velocity and gradient) and by
`NavierStokes.Unforced.CertCell.ShapeFieldExpansion` (second derivative), which prove the
harmonic expansion of a field given by shape data
(`Breakdown.CertCell.GivenShape.fieldHarmonicExpansion_of_spans`).

## What stays open

Nothing: the formulas hold for every finite sum of waves. That a given field is such a sum is
a hypothesis of each lemma; for shape data it is proved in the modules named above.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

namespace Breakdown

namespace Internal.ModeOrthogonal

end Internal.ModeOrthogonal

open Internal.ModeOrthogonal in
/-- The mode average of a finite sum of waves `Re(e^{i(2π (ν a).1 τ + (ν a).2 φ)} w a)` keeps the
waves with `ν a = ξ` or `ν a = -ξ`. If `f τ φ b` equals the sum over `a ∈ s` of these waves for all
`τ`, `φ`, then `modeAverage ξ f b` is the sum over `a ∈ s` of `w a / 2` if `ξ = ν a`, plus
`conj(w a) / 2` if `ξ = -ν a`. -/
theorem modeAverage_of_waveSum {α β : Type*} (s : Finset α) (ν : α → ℤ × ℤ) (w : α → ℂ)
    (f : ℝ → ℝ → β → ℝ) (b : β)
    (hf : ∀ τ φ : ℝ, f τ φ b = ∑ a ∈ s,
      (Complex.exp (((2 * Real.pi * ((ν a).1 : ℝ) * τ + ((ν a).2 : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
        w a).re)
    (ξ : ℤ × ℤ) :
    modeAverage ξ f b = ∑ a ∈ s, ((if ξ = ν a then w a / 2 else 0) +
      (if ξ = -ν a then starRingEnd ℂ (w a) / 2 else 0)) := by
  have hpt : ∀ τ φ : ℝ,
      Complex.exp (-(((2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ : ℝ) : ℂ) * Complex.I)) *
        ((f τ φ b : ℝ) : ℂ) =
      ∑ a ∈ s, ((w a / 2) * Complex.exp (((2 * Real.pi * (((ν a).1 - ξ.1 : ℤ) : ℝ) * τ +
          (((ν a).2 - ξ.2 : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I) +
        (starRingEnd ℂ (w a) / 2) * Complex.exp (((2 * Real.pi * ((-(ν a).1 - ξ.1 : ℤ) : ℝ) * τ +
          ((-(ν a).2 - ξ.2 : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I)) := by
    intro τ φ
    rw [hf, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => exp_neg_mul_ofReal_re_exp_mul ξ (ν a) (w a) τ φ
  unfold modeAverage
  have hI : (∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ : ℝ) : ℂ) * Complex.I)) *
        ((f τ φ b : ℝ) : ℂ)) =
      ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∑ a ∈ s, ((w a / 2) * Complex.exp (((2 * Real.pi * (((ν a).1 - ξ.1 : ℤ) : ℝ) * τ +
          (((ν a).2 - ξ.2 : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I) +
        (starRingEnd ℂ (w a) / 2) * Complex.exp (((2 * Real.pi * ((-(ν a).1 - ξ.1 : ℤ) : ℝ) * τ +
          ((-(ν a).2 - ξ.2 : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I)) :=
    intervalIntegral.integral_congr fun τ _ => intervalIntegral.integral_congr fun φ _ => hpt τ φ
  rw [hI, intervalIntegral_integral_sum_exp_eq_sum_ite, Finset.mul_sum]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    exact_mod_cast Real.pi_ne_zero
  refine Finset.sum_congr rfl fun a _ => ?_
  generalize ν a = v
  obtain ⟨n, k⟩ := v
  obtain ⟨p, q⟩ := ξ
  rw [ite_mul_ite_eq_ite_and_mul, ite_mul_ite_eq_ite_and_mul, ← add_mul, one_div, mul_comm, mul_assoc, mul_inv_cancel₀ hpi, mul_one]
  congr 1 <;> split_ifs <;> first | rfl | (exfalso; simp only [Prod.mk.injEq, Prod.neg_mk] at *; omega)

/-- If the rotated and shifted components of `v` are finite sums of waves, `modeVel ξ v σ y` keeps
the waves with `ν a = ξ` or `ν a = -ξ`. Precisely, if component `i` of
`axialRot (-φ) (v (σ + τ) (axialRot φ y))` is the sum over `a ∈ s` of
`Re(e^{i(2π (ν a).1 τ + (ν a).2 φ)} w a i)` for all `τ`, `φ`, `i`, then component `i` of
`modeVel ξ v σ y` is the sum over `a ∈ s` of `w a i / 2` if `ξ = ν a`, plus `conj(w a i) / 2` if
`ξ = -ν a`. -/
theorem modeVel_of_waveSum {α : Type*} (s : Finset α) (ν : α → ℤ × ℤ) (w : α → Fin 3 → ℂ)
    (v : ℝ → Space → Space) (σ : ℝ) (y : Space)
    (hv : ∀ (τ φ : ℝ) (i : Fin 3), axialRot (-φ) (v (σ + τ) (axialRot φ y)) i = ∑ a ∈ s,
      (Complex.exp (((2 * Real.pi * (((ν a).1) : ℝ) * τ + (((ν a).2) : ℝ) * φ : ℝ) : ℂ) * Complex.I) * w a i).re)
    (ξ : ℤ × ℤ) :
    modeVel ξ v σ y = fun i => ∑ a ∈ s, ((if ξ = ν a then w a i / 2 else 0) +
      (if ξ = -ν a then starRingEnd ℂ (w a i) / 2 else 0)) := by
  funext i
  exact modeAverage_of_waveSum s ν (fun a => w a i) _ i (fun τ φ => hv τ φ i) ξ

/-- If the rotated and shifted entries of `G` are finite sums of waves, `modeGrad ξ G σ y` keeps the
waves with `ν a = ξ` or `ν a = -ξ`. Precisely, if component `i` of
`axialRot (-φ) (G (σ + τ) (axialRot φ y) (axialRot φ e_j))` is the sum over `a ∈ s` of
`Re(e^{i(2π (ν a).1 τ + (ν a).2 φ)} w a (i, j))` for all `τ`, `φ`, `i`, `j`, then
`modeGrad ξ G σ y (i, j)` is the sum over `a ∈ s` of `w a (i, j) / 2` if `ξ = ν a`, plus
`conj(w a (i, j)) / 2` if `ξ = -ν a`. -/
theorem modeGrad_of_waveSum {α : Type*} (s : Finset α) (ν : α → ℤ × ℤ)
    (w : α → Fin 3 × Fin 3 → ℂ) (G : ℝ → Space → (Space →L[ℝ] Space)) (σ : ℝ) (y : Space)
    (hG : ∀ (τ φ : ℝ) (ij : Fin 3 × Fin 3),
      axialRot (-φ) (G (σ + τ) (axialRot φ y) (axialRot φ (unitVector ij.2))) ij.1 = ∑ a ∈ s,
        (Complex.exp (((2 * Real.pi * (((ν a).1) : ℝ) * τ + (((ν a).2) : ℝ) * φ : ℝ) : ℂ) * Complex.I) * w a ij).re)
    (ξ : ℤ × ℤ) :
    modeGrad ξ G σ y = fun ij => ∑ a ∈ s, ((if ξ = ν a then w a ij / 2 else 0) +
      (if ξ = -ν a then starRingEnd ℂ (w a ij) / 2 else 0)) := by
  funext ij
  exact modeAverage_of_waveSum s ν (fun a => w a ij) _ ij (fun τ φ => hG τ φ ij) ξ

/-- If the rotated and shifted entries of `H` are finite sums of waves, `modeSecondDeriv ξ H σ y`
keeps the waves with `ν a = ξ` or `ν a = -ξ`. Precisely, if component `i` of `axialRot (-φ) (H (σ +
τ) (axialRot φ y) (axialRot φ e_j) (axialRot φ e_l))` is the sum over `a ∈ s` of
`Re(e^{i(2π (ν a).1 τ + (ν a).2 φ)} w a (i, j, l))` for all `τ`, `φ`, `i`, `j`, `l`, then
`modeSecondDeriv ξ H σ y (i, j, l)` is the sum over `a ∈ s` of `w a (i, j, l) / 2` if `ξ = ν a`,
plus `conj(w a (i, j, l)) / 2` if `ξ = -ν a`. -/
theorem modeSecondDeriv_of_waveSum {α : Type*} (s : Finset α) (ν : α → ℤ × ℤ)
    (w : α → Fin 3 × Fin 3 × Fin 3 → ℂ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (σ : ℝ) (y : Space)
    (hH : ∀ (τ φ : ℝ) (ijl : Fin 3 × Fin 3 × Fin 3),
      axialRot (-φ) (H (σ + τ) (axialRot φ y) (axialRot φ (unitVector ijl.2.1))
        (axialRot φ (unitVector ijl.2.2))) ijl.1 = ∑ a ∈ s,
        (Complex.exp (((2 * Real.pi * (((ν a).1) : ℝ) * τ + (((ν a).2) : ℝ) * φ : ℝ) : ℂ) * Complex.I) * w a ijl).re)
    (ξ : ℤ × ℤ) :
    modeSecondDeriv ξ H σ y = fun ijl => ∑ a ∈ s, ((if ξ = ν a then w a ijl / 2 else 0) +
      (if ξ = -ν a then starRingEnd ℂ (w a ijl) / 2 else 0)) := by
  funext ijl
  exact modeAverage_of_waveSum s ν (fun a => w a ijl) _ ijl (fun τ φ => hH τ φ ijl) ξ

end Breakdown
