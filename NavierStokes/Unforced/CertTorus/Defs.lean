/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs
public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.Profile.StatementsPhysical
public import PDE.Analysis.Complex.Definitions

/-!
# The kernels, the integral operator of a profile, and the three statements of the folder

The passage from an orbit in `X` to a smooth decaying field needs the heat kernel, the Leray kernel
`lerayKernel`, its convolution `kernelConv τ F` with a tensor, and the integral operator
`profileBilin`, all defined here. Three propositions state the passage:
`Breakdown.FarField.SmoothFieldOfOrbit`, `Breakdown.FarField.IntegralEquationOfOrbit` and
`Breakdown.FarField.FarFieldDecay`. They say that an orbit is the velocity of a smooth field with a
pressure, that this field satisfies `W = profileBilin W W`, and that such a field decays.
`NavierStokes.Unforced.CertTorus.TopStatements` composes the three, and
`NavierStokes.Unforced.CertTorus.Main` applies the result to their proofs.

## Motivation

A weak profile gives an orbit in the space `X`. The construction on the torus needs a
profile: a smooth solution with a pressure and with decay. What has to be shown to pass from
an orbit to a profile? This module defines the objects and states the three propositions of
the passage. It serves the proof that a weak profile gives a profile, which the chain from a
cell system to the statement on the torus uses (question `unforced`).

## The idea

`heatKernel τ` is the heat kernel `(4πτ)^{-3/2} e^{-|x|²/(4τ)}` and `heatKernelThird i j k` its
third derivative `∂ᵢ∂ⱼ∂ₖ`. The kernel
`lerayKernel i j k τ = δᵢⱼ ∂ₖ G_τ + ∫_τ^∞ ∂ᵢ∂ⱼ∂ₖ G_ρ dρ` is the derivative `∂ₖ` of the kernel
of the heat flow composed with the projection on divergence free fields (the Oseen kernel).
So `kernelConv τ F`, the convolution of a tensor `F` with this kernel, is the heat flow of
the projected divergence of `F`. In self-similar variables the Duhamel integral over the whole
past of the nonlinear term is
`profileBilin a b (s, y) = -∫₀^∞ (1 + τ)⁻¹ kernelConv τ (a_τ ⊗ b_τ) (y) dτ` with
`a_τ(z) = a(s - log(1 + τ), z/√(1 + τ))`. The three propositions are: an orbit is the velocity
of a smooth field with a pressure (`SmoothFieldOfOrbit`); that field satisfies
`W = profileBilin W W` (`IntegralEquationOfOrbit`); a field with both properties decays
(`FarFieldDecay`).

## Main results

* **definition** `Breakdown.FarField.heatKernel`, `Breakdown.FarField.heatKernelThird`,
  `Breakdown.FarField.lerayKernel`, `Breakdown.FarField.kernelConv`: the kernels and the
  convolution described above.
* **definition** `Breakdown.tensorField` (in `NavierStokes.Unforced.Space.Coord`),
  `Breakdown.FarField.similarityShift`, `Breakdown.FarField.profileBilin`: the tensor `a ⊗ b`, the
  field `a_τ`, and the integral operator.
* **definition** `Breakdown.FarField.WeightedBound`, `Breakdown.FarField.UniformDerivBound`,
  `Breakdown.FarField.TailVanishes`: `(1 + |y|)^γ ‖a(s, y)‖ ≤ C` for all `s`, `y`; the
  derivatives of `W(s, ·)` up to the order `n` are bounded by `C`; `W(s, y)` tends to zero as
  `|y| → ∞`, uniformly in `s`.
* **definition** `Breakdown.FarField.IsSmoothOrbitField`: ten clauses on `(W, q, P, R)`:
  `P > 0`; `W` and `q` smooth in `(s, y)`; the similarity equation with residual zero; zero
  divergence; `W(s + P, y) = R W(s, R⁻¹y)`; `W` not identically zero; derivatives up to the
  order three bounded; vanishing tail; `∇q(s, ·)` square integrable for every `s`.
* **definition** `Breakdown.FarField.IsRegularOrbitField`: a smooth orbit field with
  `W = profileBilin W W` at every point.
* **definition** `Breakdown.FarField.IsVelocityOf`, `Breakdown.FarField.SmoothFieldOfOrbit`:
  `W(s, ·)` is almost everywhere the velocity of `w(s)`; every orbit of the realization on the
  Fourier side is the velocity of some smooth orbit field.
* **definition** `Breakdown.FarField.IntegralEquationOfOrbit`: a smooth orbit field that is
  the velocity of an orbit satisfies `W = profileBilin W W`.
* **definition** `Breakdown.FarField.DecayBounds`, `Breakdown.FarField.FarFieldDecay`:
  `|∇ʲW| ≤ C/(1 + |y|)^{j+1}` for `j ≤ 2` and `|∇q| ≤ C/(1 + |y|)³`; every regular orbit field
  has such a `C`.

Apart from the basic lemmas of its last section, the module has only definitions.

* **general lemma** `Breakdown.FarField.continuous_heatKernel`,
  `Breakdown.FarField.heatKernel_nonneg_of_pos`, `Breakdown.FarField.integrable_heatKernel`,
  `Breakdown.FarField.heatKernelThird_measurable`, `Breakdown.FarField.third_meas` and 1 more, in
  the last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Defs` (the similarity residual),
`NavierStokes.Unforced.FreqTr.Realization` (`Breakdown.Freq.realization`,
`Breakdown.Freq.velocity`) and `NavierStokes.Unforced.Profile.StatementsPhysical`. The three
propositions are proved in `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`,
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` and
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`, and composed in
`NavierStokes.Unforced.CertTorus.TopStatements` and `NavierStokes.Unforced.CertTorus.Main`.

## What stays open

Apart from the basic lemmas of its last section, the module only defines. The three propositions are
statements about every orbit and every field of the classes; they are proved elsewhere in the
folder. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

open Freq

def heatKernel (τ : ℝ) (x : Space) : ℝ :=
  (4 * π * τ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖x‖ ^ 2) / (4 * τ))

def heatKernelThird (i j k : Fin 3) (ρ : ℝ) (x : Space) : ℝ :=
  ((if j = k then x i else 0) + (if i = k then x j else 0) + (if i = j then x k else 0)) /
      (4 * ρ ^ 2) * heatKernel ρ x
    - x i * x j * x k / (8 * ρ ^ 3) * heatKernel ρ x

def lerayKernel (i j k : Fin 3) (τ : ℝ) (x : Space) : ℝ :=
  (if i = j then -(x k / (2 * τ)) * heatKernel τ x else 0) + ∫ ρ in Ioi τ, heatKernelThird i j k ρ x

def kernelConv (τ : ℝ) (F : Space → Fin 3 → Fin 3 → ℝ) (y : Space) : Space :=
  ∑ i : Fin 3, (∫ z, ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y - z) * F z j k) • unitVector i

def similarityShift (a : ℝ → Space → Space) (s τ : ℝ) : Space → Space := fun z =>
  a (s - Real.log (1 + τ)) ((Real.sqrt (1 + τ))⁻¹ • z)

def profileBilin (a b : ℝ → Space → Space) (s : ℝ) (y : Space) : Space :=
  -∫ τ in Ioi (0 : ℝ), (1 + τ)⁻¹ • kernelConv τ (tensorField (similarityShift a s τ) (similarityShift b s τ)) y

def WeightedBound {E : Type*} [Norm E] (a : ℝ → Space → E) (γ C : ℝ) : Prop :=
  ∀ s y, (1 + ‖y‖) ^ γ * ‖a s y‖ ≤ C

def UniformDerivBound (W : ℝ → Space → Space) (n : ℕ) (C : ℝ) : Prop :=
  ∀ j ≤ n, ∀ s y, ‖iteratedFDeriv ℝ j (W s) y‖ ≤ C

def TailVanishes (W : ℝ → Space → Space) : Prop :=
  ∀ ε > 0, ∃ R₀ : ℝ, ∀ s y, R₀ ≤ ‖y‖ → ‖W s y‖ ≤ ε

/-- Ten clauses on `(W, q, P, R)` for a smooth orbit field. `P > 0`, `W` and `q` are smooth in
`(s, y)`, `SimilarityResidual W q s y = 0`, `divergenceAt (W s) y = 0`, and
`W (s + P) y = R (W s (R.symm y))`. Also `W` is not identically zero, its derivatives up to the
order three are bounded, its tail vanishes (`TailVanishes W`), and `fderiv ℝ (q s)` is square
integrable for every `s`. -/
structure IsSmoothOrbitField (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (P : ℝ)
    (R : Space ≃ₗᵢ[ℝ] Space) : Prop where
  period_pos : 0 < P
  smooth_field : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2)
  smooth_pressure : ContDiff ℝ ∞ (fun z : ℝ × Space => q z.1 z.2)
  residual : ∀ s y, SimilarityResidual W q s y = 0
  divergence : ∀ s y, divergenceAt (W s) y = 0
  periodic : ∀ s y, W (s + P) y = R (W s (R.symm y))
  nonzero : ∃ s y, W s y ≠ 0
  deriv_bound : ∃ C, UniformDerivBound W 3 C
  tail : TailVanishes W
  pressure_sq : ∀ s, MemLp (fun y => fderiv ℝ (q s) y) 2 volume

/-- A smooth orbit field (`IsSmoothOrbitField W q P R`) with `W s y = profileBilin W W s y` at every
`s`, `y`. -/
structure IsRegularOrbitField (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (P : ℝ)
    (R : Space ≃ₗᵢ[ℝ] Space) : Prop extends IsSmoothOrbitField W q P R where
  integral_eq : ∀ s y, W s y = profileBilin W W s y

def IsVelocityOf (w : ℝ → X) (W : ℝ → Space → Space) : Prop :=
  ∀ s, (velocity (w s) : Space → Space) =ᵐ[volume] W s

def SmoothFieldOfOrbit : Prop :=
  ∀ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space), realization.F.IsOrbit (realization.rot R) w P →
    ∃ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ), IsSmoothOrbitField W q P R ∧ IsVelocityOf w W

/-- The proposition that a smooth orbit field that is the velocity of an orbit satisfies the
integral equation `W s y = profileBilin W W s y`. The hypotheses are
`realization.F.IsOrbit (realization.rot R) w P`, `IsSmoothOrbitField W q P R` and
`IsVelocityOf w W`. -/
def IntegralEquationOfOrbit : Prop :=
  ∀ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (W : ℝ → Space → Space) (q : ℝ → Space → ℝ),
    realization.F.IsOrbit (realization.rot R) w P → IsSmoothOrbitField W q P R → IsVelocityOf w W →
      ∀ s y, W s y = profileBilin W W s y

def DecayBounds (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ) : Prop :=
  (∀ s y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W s) y‖ ≤ C / (1 + ‖y‖) ^ (j + 1)) ∧
    ∀ s y, ‖fderiv ℝ (q s) y‖ ≤ C / (1 + ‖y‖) ^ 3

def FarFieldDecay : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space),
    IsRegularOrbitField W q P R → ∃ C, DecayBounds W q C

end Breakdown.FarField

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FarField

section

open MeasureTheory Set Real Filter

/-- If `0 < T`, then the heat kernel `heatKernel T` is integrable on `ℝ³`. It is a constant times
the Gaussian `exp (-‖x‖ ^ 2 / (4 * T))`, which is integrable. -/
theorem integrable_heatKernel {T : ℝ} (hT : 0 < T) : Integrable (heatKernel T) := by
  have hb : 0 < ((1 / (4 * T) : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h := ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Space)).norm).const_mul
    ((4 * π * T) ^ (-(3 / 2 : ℝ)))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  unfold heatKernel
  congr 2
  simp only [neg_mul, Complex.neg_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- For every real `T`, the heat kernel `x ↦ heatKernel T x` is continuous on `ℝ³`. -/
theorem continuous_heatKernel (T : ℝ) : Continuous (heatKernel T) := by
  unfold heatKernel
  fun_prop

end

section

open MeasureTheory Set Real Filter Topology

/-- The heat kernel `(τ, x) ↦ heatKernel τ x`, with
`heatKernel τ x = (4 * π * τ) ^ (-(3 / 2)) * exp (-‖x‖ ^ 2 / (4 * τ))`, is a measurable function
on `ℝ × ℝ³`. -/
theorem heatKernel_measurable_prod :
    Measurable (fun q : ℝ × Space => heatKernel q.1 q.2) := by
  unfold heatKernel
  fun_prop

/-- For all indices `i`, `j`, `k` and every `y` in `ℝ³`, the function
`ρ ↦ heatKernelThird i j k ρ y` is measurable on `ℝ`. -/
theorem third_meas (i j k : Fin 3) (y : Space) : Measurable (fun ρ => heatKernelThird i j k ρ y) := by
  unfold heatKernelThird heatKernel; fun_prop

/-- If `0 < ρ`, then `0 ≤ heatKernel ρ x` for every `x` in `ℝ³`. -/
theorem heatKernel_nonneg_of_pos {ρ : ℝ} (hρ : 0 < ρ) (x : Space) : 0 ≤ heatKernel ρ x := by
  unfold heatKernel
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

end

open MeasureTheory Set Real Filter Topology in
/-- For all indices `i`, `j`, `k`, the function `(ρ, x) ↦ heatKernelThird i j k ρ x`, the formula
for the third derivative `∂ᵢ∂ⱼ∂ₖ` of the heat kernel, is measurable on `ℝ × ℝ³`. -/
theorem heatKernelThird_measurable (i j k : Fin 3) :
    Measurable (fun q : ℝ × Space => heatKernelThird i j k q.1 q.2) := by
  unfold heatKernelThird
  have h1 := (coordIf_continuous (j = k) i).measurable
  have h2 := (coordIf_continuous (i = k) j).measurable
  have h3 := (coordIf_continuous (i = j) k).measurable
  have hH := heatKernel_measurable_prod
  fun_prop

end Breakdown.FarField
