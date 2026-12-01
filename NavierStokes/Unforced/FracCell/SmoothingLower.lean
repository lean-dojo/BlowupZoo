/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StClauses
public import NavierStokes.Unforced.FracCert.SecondSymbol
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions

/-!
# The smoothing form bounds a Fourier integral with the symbol `x/(λ + x)`

## Motivation

A cell certificate controls combinations of its rows through the smoothing form
`smoothingForm λ φ`, the infimum of `∫ |φ - ψ|² + λ⁻¹ ∫ |Dψ|²` over fields `ψ` with a weak
gradient. The step from a cell certificate to a steady certificate has to bound the row norm
of a field that is given by a Fourier multiplier. The link is a lower bound of the smoothing
form by an integral on the Fourier side. This module proves it. It serves the analogue with
fractional dissipation, in the clause `split_rows` of the steady certificate (question
`unforced`).

## The idea

Let `x = (2π|ξ|)²`. For a field `ψ` in `L²` with weak gradient `Dψ` in `L²`, the Fourier
transform of `∂ⱼψ` is `2πi ξⱼ ψ̂`, so by the theorem of Plancherel
`∫ |φ - ψ|² = ∫ |φ̂ - ψ̂|²` and `∫ |Dψ|² = ∫ x |ψ̂|²`. For each `ξ` and all vectors `a`, `b`,
`(x/(λ + x)) |a|² ≤ |a - b|² + x |b|²/λ`. This follows from the scalar inequality
`(x/(λ + x)) (s + t)² ≤ s² + x t²/λ`, whose difference is `(λ s - x t)²/(λ (λ + x))`. With
`a = φ̂(ξ)`, `b = ψ̂(ξ)`, integration gives the bound for every `ψ`, hence for the infimum.

## Main results

* **general lemma** `Breakdown.CellCert.smoothingLower`: the proposition `SmoothingLowerStatement`.
  For every `λ > 0` and every `φ` in `L²(ℝ³; ℝ³)`, `∫ (x/(λ + x)) |φ̂(ξ)|² dξ ≤ smoothingForm λ φ`
  with `x = (2π|ξ|)²`.
* **general lemma** `Breakdown.CellCert.Internal.SmoothingLower.scalar_bound`,
  `Breakdown.CellCert.Internal.SmoothingLower.vec_bound`: the two pointwise inequalities, for
  `λ > 0` and `x ≥ 0`.
* **general lemma** `Breakdown.CellCert.Internal.SmoothingLower.hat_grad`: for `ψ` in `L²` with weak
  gradient `Dψ`, `|Dψ|²` integrable, the transform of `Dψ(eⱼ)` is `2πi ξⱼ ψ̂` almost everywhere.
* **general lemma** `Breakdown.CellCert.Internal.SmoothingLower.freq_energy`: under the same
  hypotheses, `x |ψ̂|²` is the sum over `j` of the squares of the transforms of `Dψ(eⱼ)`.
* **general lemma** `Breakdown.CellCert.Internal.SmoothingLower.bound_one`: the inequality for one
  `ψ`.

The module has 4 further lemmas on square integrability and on the transform of a difference.

## Relations

`Breakdown.CellCert.SmoothingLowerStatement` is defined in
`NavierStokes.Unforced.FracCell.StClauses`, the smoothing form in
`NavierStokes.Unforced.FracCell.Defs`. The proof uses the Fourier transform of a weak
derivative and the identity of Plancherel from `NavierStokes.Unforced.FracCert.SecondSymbol`.
`NavierStokes.Unforced.FracCell.CertificateOfCell` passes the result to
`Breakdown.CellCert.splitRows_of`.

## What stays open

Nothing: the lemma is proved for all `λ > 0` and all square integrable fields.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

namespace Internal.SmoothingLower

open Freq SteadyCert.Internal.SecondSymbol

theorem scalar_bound {lam x s t : ℝ} (hl : 0 < lam) (hx : 0 ≤ x) :
    ratioFn lam x * (s + t) ^ 2 ≤ s ^ 2 + x * t ^ 2 / lam := by
  unfold ratioFn
  have hlx : 0 < lam + x := by linarith
  have key : s ^ 2 + x * t ^ 2 / lam - x / (lam + x) * (s + t) ^ 2 =
      (lam * s - x * t) ^ 2 / (lam * (lam + x)) := by
    field_simp
    ring
  have : 0 ≤ (lam * s - x * t) ^ 2 / (lam * (lam + x)) := by positivity
  linarith

theorem vec_bound {lam x : ℝ} (hl : 0 < lam) (hx : 0 ≤ x) (a b : Coef) :
    ratioFn lam x * ‖a‖ ^ 2 ≤ ‖a - b‖ ^ 2 + x * ‖b‖ ^ 2 / lam := by
  have h1 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    have := norm_sub_norm_le a b
    linarith
  have hr : 0 ≤ ratioFn lam x := div_nonneg hx (by linarith)
  calc ratioFn lam x * ‖a‖ ^ 2 ≤ ratioFn lam x * (‖a - b‖ + ‖b‖) ^ 2 := by gcongr
    _ ≤ _ := scalar_bound hl hx

theorem sq_integrable {f : Space → Coef} (hf : MemLp f 2 volume) :
    Integrable (fun ξ => ‖f ξ‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

theorem sq_integrable_real {f : Space → Space} (hf : MemLp f 2 volume) :
    Integrable (fun y => ‖f y‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

theorem hat_grad {ψ : Space → Space} {Dψ : Space → (Space →L[ℝ] Space)} (hψ : MemLp ψ 2 volume)
    (hD : AEStronglyMeasurable Dψ volume) (hE : Integrable (fun y => entrySq (Dψ y)))
    (hw : IsWeakGradientOf ψ Dψ) (j : Fin 3) :
    (hatOf (fun y => Dψ y (unitVector j)) : Space → Coef) =ᵐ[volume]
      fun ξ => ((2 * π * Complex.I) * ((ξ j : ℝ) : ℂ)) • (hatOf ψ : Space → Coef) ξ := by
  set G : Space → (Space →L[ℝ] Space) :=
    fun y => (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).smulRight (ψ y) with hG
  have hGi : ∀ i, WeakProfile.gradComponent G i = fun y => (unitVector i : Space) 0 • ψ y := by
    intro i
    funext y
    simp [WeakProfile.gradComponent, G, ContinuousLinearMap.smulRight_apply]
  have hm : ∀ i, MemLp (WeakProfile.gradComponent G i) 2 volume := by
    intro i
    rw [hGi i]
    exact hψ.const_smul ((unitVector i : Space) 0)
  have h0 : WeakProfile.gradComponent G 0 = ψ := by
    rw [hGi 0]
    funext y
    simp [unitVector]
  have hw' : ∀ φ : Space → ℝ, IsTestScalar φ →
      ∫ y, fderiv ℝ φ y (unitVector j) • G y (unitVector 0) = -∫ y, φ y • Dψ y (unitVector j) := by
    intro φ hφ
    have e : ∀ y, G y (unitVector 0) = ψ y := fun y => congrFun h0 y
    simp only [e]
    exact hw φ hφ j
  have h := hat_deriv (G := G) (f' := fun y => Dψ y (unitVector j)) hm (memLp_comp hD hE j) hw'
  have hc : WeakProfile.Internal.GradientFreqTr.hatComp G 0 = hatOf ψ := by
    show freqTrR (complexify (toLpOrZero 2 (WeakProfile.gradComponent G 0))) =
      freqTrR (complexify (toLpOrZero 2 ψ))
    rw [h0]
  rw [hc] at h
  exact h

theorem freq_energy {ψ : Space → Space} {Dψ : Space → (Space →L[ℝ] Space)} (hψ : MemLp ψ 2 volume)
    (hD : AEStronglyMeasurable Dψ volume) (hE : Integrable (fun y => entrySq (Dψ y)))
    (hw : IsWeakGradientOf ψ Dψ) :
    (fun ξ => freqPow 2 ξ * ‖(hatOf ψ : Space → Coef) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ => ∑ j : Fin 3, ‖(hatOf (fun y => Dψ y (unitVector j)) : Space → Coef) ξ‖ ^ 2 := by
  filter_upwards [ae_all_iff.2 fun j => hat_grad hψ hD hE hw j] with ξ h
  simp only [h, norm_two_pi_I_mul_smul_sq_coef, SteadyCert.freqPow_two, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum, Finset.sum_mul]

theorem hat_sub {φ ψ : Space → Space} (hφ : MemLp φ 2 volume) (hψ : MemLp ψ 2 volume) :
    (hatOf (fun y => φ y - ψ y) : Space → Coef) =ᵐ[volume]
      fun ξ => (hatOf φ : Space → Coef) ξ - (hatOf ψ : Space → Coef) ξ := by
  have hs : MemLp (fun y => φ y - ψ y) 2 volume := hφ.sub hψ
  have hL : toLpOrZero 2 (fun y => φ y - ψ y) = toLpOrZero 2 φ - toLpOrZero 2 ψ := by
    apply Lp.ext
    filter_upwards [Freq.toLpOrZero_coe hs,
      Lp.coeFn_sub (toLpOrZero 2 φ) (toLpOrZero 2 ψ),
      Freq.toLpOrZero_coe hφ,
      Freq.toLpOrZero_coe hψ] with y h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
  have hH : hatOf (fun y => φ y - ψ y) = hatOf φ - hatOf ψ := by
    simp only [hatOf, hL, map_sub]
  rw [hH]
  exact Lp.coeFn_sub _ _

theorem bound_one {lam : ℝ} (hl : 0 < lam) {φ ψ : Space → Space} {Dψ : Space → (Space →L[ℝ] Space)}
    (hφ : MemLp φ 2 volume) (hψ : MemLp ψ 2 volume)
    (hD : AEStronglyMeasurable Dψ volume) (hE : Integrable (fun y => entrySq (Dψ y)))
    (hw : IsWeakGradientOf ψ Dψ) :
    (∫ ξ, ratioFn lam (freqPow 2 ξ) * ‖(fieldSymbol φ : Space → Coef) ξ‖ ^ 2) ≤
      (∫ y, ‖φ y - ψ y‖ ^ 2) + (1 / lam) * ∫ y, entrySq (Dψ y) := by
  have hfs : fieldSymbol φ = hatOf φ := rfl
  rw [hfs]
  have hA : Integrable (fun ξ => ‖(hatOf (fun y => φ y - ψ y) : Space → Coef) ξ‖ ^ 2) volume :=
    sq_integrable (Lp.memLp _)
  have hB : Integrable (fun ξ => ∑ j : Fin 3,
      ‖(hatOf (fun y => Dψ y (unitVector j)) : Space → Coef) ξ‖ ^ 2) volume :=
    integrable_finsetSum _ fun j _ => sq_integrable (Lp.memLp _)
  have e1 : ∫ y, ‖φ y - ψ y‖ ^ 2 = ∫ ξ, ‖(hatOf (fun y => φ y - ψ y) : Space → Coef) ξ‖ ^ 2 :=
    integral_sq_hat (hφ.sub hψ)
  have e2 : ∫ y, entrySq (Dψ y) = ∫ ξ, ∑ j : Fin 3,
      ‖(hatOf (fun y => Dψ y (unitVector j)) : Space → Coef) ξ‖ ^ 2 := by
    rw [integral_finsetSum _ fun j _ => sq_integrable (Lp.memLp _)]
    simp only [entrySq]
    rw [integral_finsetSum _ fun j _ => sq_integrable_real (f := fun y => Dψ y (unitVector j)) (memLp_comp hD hE j)]
    exact Finset.sum_congr rfl fun j _ => integral_sq_hat (memLp_comp hD hE j)
  rw [e1, e2, ← integral_const_mul, ← integral_add hA (hB.const_mul _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ => ?_) (hA.add (hB.const_mul _)) ?_
  · exact mul_nonneg (div_nonneg (SteadyCert.freqPow_two_nonneg ξ) (by linarith [SteadyCert.freqPow_two_nonneg ξ]))
      (by positivity)
  filter_upwards [hat_sub hφ hψ, freq_energy hψ hD hE hw] with ξ h1 h2
  rw [h1, ← h2]
  have := vec_bound hl (SteadyCert.freqPow_two_nonneg ξ) ((hatOf φ : Space → Coef) ξ) ((hatOf ψ : Space → Coef) ξ)
  calc _ ≤ _ := this
    _ = _ := by ring

end Internal.SmoothingLower

theorem smoothingLower : SmoothingLowerStatement := by
  intro lam hl φ hφ
  apply le_csInf
  · refine ⟨_, 0, 0, MemLp.zero, aestronglyMeasurable_const, ?_, ?_, rfl⟩
    · simp [entrySq]
    · intro f _ j
      simp
  · rintro r ⟨ψ, Dψ, hψ, hD, hE, hw, rfl⟩
    exact Internal.SmoothingLower.bound_one hl hφ hψ hD hE hw

end CellCert

end Breakdown
