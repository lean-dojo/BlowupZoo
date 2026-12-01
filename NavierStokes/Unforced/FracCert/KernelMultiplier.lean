/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCert.StKernel
public import PDE.Analysis.Scalar.Powers
public import PDE.Analysis.Topology.Series

/-!
# A homogeneous multiplier of degree `d` improves the decay by `d` powers

## Motivation

The fractional power of the profile and the model of its pressure are homogeneous multipliers
applied to functions that decay like a power. The decay of the result is needed with all
derivatives. This module proves it from the dyadic decomposition. It serves the step "a weak
rotating profile is a profile" of the analogue with fractional dissipation
(question `unforced`).

## The idea

Let `f` satisfy `|∇ⁱf(y)| ≤ C (1 + |y|)^{-(β+i)}` and let `σ` be homogeneous of degree `d ≥ 0`.
The function `g`, the inverse Fourier transform of `σ` times the transform of `f`, is the sum
of its dyadic pieces. For `|y| ≥ 2` the piece `l` is at most `2^{(d+i+β) l}` if `2ˡ |y| ≤ 1` and
decays in `l` otherwise. Each of the three terms is bounded by a term of the form
`2^{a l} (1 + 2ˡ |y|)^{-N}`, whose sum over `l` is at most `C |y|⁻ᵃ`. With `a = d + i + β` this
gives `|∇ⁱg(y)| ≤ C |y|^{-(β+d+i)}`. For `|y| ≤ 2` the derivative is bounded because `g` is
smooth.

## Main results

* **general lemma** `Breakdown.FracCert.homogeneousMultiplier_of`: assume `RingCutoffStatement`,
  `DyadicSplitStatement`, `DyadicPieceBoundStatement` and `DyadicSumStatement`. Then for `d ≥ 0`,
  `0 < β < 3`, a homogeneous symbol `σ` of degree `d`, `f` with `IsWeightedSmooth f β`, a
  transform `F` of `f` and `σ F` with all moments in `L¹`, the inverse Fourier transform of
  `σ F` satisfies `IsWeightedSmooth` with the exponent `β + d`
  (`HomogeneousMultiplierStatement`).
* **general lemma** `Breakdown.FracInternal.KernelMultiplier.far_sum`: under `DyadicSumStatement`,
  for `a > 0`, `e₁, e₂ < 0` and `p₁ - e₁ = p₂ - e₂ = -a`, the sum over `l` of the function that is
  `2^{a l}` if `2ˡ ρ ≤ 1` and `2^{e₁ l} ρ^{p₁} + 2^{e₂ l} ρ^{p₂}` otherwise is at most `K ρ⁻ᵃ`.

There are 3 further lemmas.

## Relations

The four hypotheses are proved in `NavierStokes.Unforced.FracCert.KernelRingCutoff`,
`NavierStokes.Unforced.FracCert.KernelDyadicSplit`, `NavierStokes.Unforced.FracCert.KernelExports`
and `NavierStokes.Unforced.FracCert.KernelDyadicSum`. `NavierStokes.Unforced.FracCert.Main`
passes the result to `Breakdown.FracCert.powerDecay_of` (decay of the fractional power of the
profile) and to `Breakdown.FracCert.DecayPressureModel.modelPressureDecay_of`.

The module uses the shared lemmas `PDE.Analysis.ite_two_rpow_le_add_rpow_neg` of
`PDE.Analysis.Scalar.Powers`.

## What stays open

Nothing beyond the four hypotheses, which the modules named above prove.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory Real

noncomputable section

namespace Breakdown.FracInternal.KernelMultiplier

lemma far_sum (h4 : Breakdown.FracCert.DyadicSumStatement) (a e1 e2 p1 p2 : ℝ) (ha : 0 < a) (he1 : e1 < 0)
    (he2 : e2 < 0) (hp1 : p1 - e1 = -a) (hp2 : p2 - e2 = -a) :
    ∃ K : ℝ, ∀ ρ : ℝ, 0 < ρ →
      Summable (fun l : ℤ => if (2:ℝ) ^ (l:ℝ) * ρ ≤ 1 then (2:ℝ) ^ (a * l)
        else (2:ℝ) ^ (e1 * l) * ρ ^ p1 + (2:ℝ) ^ (e2 * l) * ρ ^ p2) ∧
      ∑' l : ℤ, (if (2:ℝ) ^ (l:ℝ) * ρ ≤ 1 then (2:ℝ) ^ (a * l)
        else (2:ℝ) ^ (e1 * l) * ρ ^ p1 + (2:ℝ) ^ (e2 * l) * ρ ^ p2) ≤ K * ρ ^ (-a) := by
  obtain ⟨C1, hC1⟩ := h4 a (a + 1) ha (by linarith)
  obtain ⟨C2, hC2⟩ := h4 1 (1 - e1) one_pos (by linarith)
  obtain ⟨C3, hC3⟩ := h4 1 (1 - e2) one_pos (by linarith)
  refine ⟨2 ^ (a + 1) * C1 + 2 ^ (1 - e1) * C2 + 2 ^ (1 - e2) * C3, fun ρ hρ => ?_⟩
  obtain ⟨s1, t1⟩ := hC1 ρ hρ
  obtain ⟨s2, t2⟩ := hC2 ρ hρ
  obtain ⟨s3, t3⟩ := hC3 ρ hρ
  have hfn : ∀ l : ℤ, 0 ≤ (if (2:ℝ) ^ (l:ℝ) * ρ ≤ 1 then (2:ℝ) ^ (a * l)
        else (2:ℝ) ^ (e1 * l) * ρ ^ p1 + (2:ℝ) ^ (e2 * l) * ρ ^ p2) := by
    intro l; split_ifs <;> positivity
  have hA2n : (0:ℝ) ≤ 2 ^ (1 - e1) * ρ ^ (1 - e1) * ρ ^ p1 := by positivity
  have hA3n : (0:ℝ) ≤ 2 ^ (1 - e2) * ρ ^ (1 - e2) * ρ ^ p2 := by positivity
  obtain ⟨hs, hle⟩ := summable_tsum_le_of_le_linear_combination _ _ _ _ _ _ _ hfn
    (fun l => ite_two_rpow_le_add_rpow_neg a e1 e2 p1 p2 ρ l ha he1 he2 hρ) s1 s2 s3
  refine ⟨hs, hle.trans ?_⟩
  have e2' : 2 ^ (1 - e1) * ρ ^ (1 - e1) * ρ ^ p1 * ρ ^ (-(1:ℝ)) = 2 ^ (1 - e1) * ρ ^ (-a) := by
    rw [mul_assoc, mul_assoc, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 2; linarith
  have e3' : 2 ^ (1 - e2) * ρ ^ (1 - e2) * ρ ^ p2 * ρ ^ (-(1:ℝ)) = 2 ^ (1 - e2) * ρ ^ (-a) := by
    rw [mul_assoc, mul_assoc, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 2; linarith
  have u1 := mul_le_mul_of_nonneg_left t1 (by positivity : (0:ℝ) ≤ 2 ^ (a + 1))
  have u2 := mul_le_mul_of_nonneg_left t2 hA2n
  have u3 := mul_le_mul_of_nonneg_left t3 hA3n
  have w2 : 2 ^ (1 - e1) * ρ ^ (1 - e1) * ρ ^ p1 * (C2 * ρ ^ (-(1:ℝ)))
      = 2 ^ (1 - e1) * C2 * ρ ^ (-a) := by
    rw [mul_left_comm, e2']; ring
  have w3 : 2 ^ (1 - e2) * ρ ^ (1 - e2) * ρ ^ p2 * (C3 * ρ ^ (-(1:ℝ)))
      = 2 ^ (1 - e2) * C3 * ρ ^ (-a) := by
    rw [mul_left_comm, e3']; ring
  rw [w2] at u2
  rw [w3] at u3
  have := add_le_add (add_le_add u1 u2) u3
  linarith

end Breakdown.FracInternal.KernelMultiplier

namespace Breakdown.FracCert

open Breakdown.FracInternal.KernelMultiplier in
theorem homogeneousMultiplier_of (h1 : RingCutoffStatement) (h2 : DyadicSplitStatement)
    (h3 : DyadicPieceBoundStatement) (h4 : DyadicSumStatement) :
    HomogeneousMultiplierStatement := by
  intro σ d β hd hβ hβ3 hσ f F hf hF hM
  obtain ⟨θ, hθ⟩ := h1
  obtain ⟨hsmooth, hsum⟩ := h2 σ d β θ hd hβ hβ3 hσ hθ f F hf hF hM
  refine ⟨hsmooth, fun i => ?_⟩
  have hcont : Continuous (iteratedFDeriv ℝ i
      (FourierTransform.fourierInv (fun ξ => σ ξ * F ξ))) :=
    hsmooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn
    hcont.continuousOn
  obtain ⟨C, hC⟩ := h3 σ d β θ hd hβ hβ3 hσ hθ f hf i
  have hc : d ≤ (⌈d⌉₊ : ℝ) := Nat.le_ceil d
  obtain ⟨K, hK⟩ := far_sum h4 (d + i + β) (d - 2 * (⌈d⌉₊ + 1)) (d - 1 - ⌈d⌉₊)
    (-(β + i + 2 * (⌈d⌉₊ + 1))) (-(1 + β + ⌈d⌉₊ + i)) (by positivity) (by linarith)
    (by linarith) (by ring) (by ring)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hexp : 0 ≤ β + d + i := by positivity
  refine ⟨max (3 ^ (β + d + i) * B) (2 ^ (β + d + i) * (max C 0 * K)), fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ 2
  · have hyb : y ∈ Metric.closedBall (0 : Space) 2 := by simpa using hy
    have hp : (1 + ‖y‖) ^ (β + d + i) ≤ 3 ^ (β + d + i) :=
      Real.rpow_le_rpow (by positivity) (by linarith) hexp
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul hp (hB y hyb) (norm_nonneg _) (by positivity)
  · push Not at hy
    have hρ : 0 < ‖y‖ := by linarith
    obtain ⟨hs, ht⟩ := hK ‖y‖ hρ
    have hnorm := HasSum.norm_le_of_bounded (hsum i y) (hs.hasSum.mul_left (max C 0))
      (fun l => (hC l y hy.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by split_ifs <;> positivity)))
    have hD : ‖iteratedFDeriv ℝ i (FourierTransform.fourierInv (fun ξ => σ ξ * F ξ)) y‖
        ≤ max C 0 * K * ‖y‖ ^ (-(β + d + i)) := by
      rw [show -(β + d + i) = -(d + i + β) by ring, mul_assoc]
      exact hnorm.trans (mul_le_mul_of_nonneg_left ht (le_max_right _ _))
    have hp : (1 + ‖y‖) ^ (β + d + i) ≤ (2 * ‖y‖) ^ (β + d + i) :=
      Real.rpow_le_rpow (by positivity) (by linarith) hexp
    have hcancel : (2 * ‖y‖) ^ (β + d + i) * ‖y‖ ^ (-(β + d + i)) = 2 ^ (β + d + i) := by
      rw [Real.mul_rpow (by norm_num) hρ.le, mul_assoc, ← Real.rpow_add hρ, add_neg_cancel,
        Real.rpow_zero, mul_one]
    refine le_trans ?_ (le_max_right _ _)
    have hK0 : 0 ≤ max C 0 * K * ‖y‖ ^ (-(β + d + i)) :=
      (norm_nonneg _).trans hD
    calc (1 + ‖y‖) ^ (β + d + i) * ‖iteratedFDeriv ℝ i
          (FourierTransform.fourierInv (fun ξ => σ ξ * F ξ)) y‖
        ≤ (2 * ‖y‖) ^ (β + d + i) * (max C 0 * K * ‖y‖ ^ (-(β + d + i))) :=
          mul_le_mul hp hD (norm_nonneg _) (by positivity)
      _ = 2 ^ (β + d + i) * (max C 0 * K) := by
          rw [← hcancel]; ring

end Breakdown.FracCert
