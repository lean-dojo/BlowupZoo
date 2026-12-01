/-
Copyright 2026 Anthropic, PBC
SPDX-License-Identifier: Apache-2.0

The orthogonality calculation is adapted from `CCPoint.Exact.perp_deriv_coeff`
and `CCPoint.Exact.pressureCoeff_cancels` in
`sources/ccpoint-lean/CCPoint/Exact/Layer.lean`.

Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AffineIdentities.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Ring

/-!
# The pairing `k · a` of a wave, and what the pressure coefficient does

For a wave vector with `k' = -Dᵀ k` and an amplitude with `a' = -D a + p k`, the product rule gives
`(k · a)' = -2 k · D a + p |k|²`, for an operator `D` and any real `p`.
`TorusEuler.hasDerivWithinAt_affineWavePairing_zero` is the case `p = 2 k · D a / |k|²` with
`k ≠ 0`: the derivative of `k · a` is zero. `Euler.Torus.Affine.Propagation` and
`Euler.Torus.Amplification.PhysicalGrowthPropagator` integrate it to `k · a = 0` on an interval.

## Motivation

Why does the amplitude of a wave stay perpendicular to its wave vector? In Lemma 2.1 of the
paper (Subsection 2.1) the amplitude equation `a' = -D a + p_w k` contains the pressure
coefficient `p_w = 2 k · D a / |k|²`, and the proof notes that this choice gives
`(k · a)' = -2 k · D a + p_w |k|² = 0`. Perpendicularity is what makes a wave divergence-free
and removes its self-advection, for the exact wave on `ℝ³` and for the localized waves on the
torus. This module proves the formula for the derivative of `k · a` with an arbitrary
coefficient, and that it vanishes for the coefficient of (2.1).

## The idea

By the product rule, `(k · a)' = k' · a + k · a' = -(Dᵀ k) · a + k · (-D a + p k)`, which is
`-2 k · D a + p |k|²`. The factor two is there because the transport of `k` and the stretching
of `a` each contribute `k · D a`. For `p = 2 k · D a / |k|²` and `k ≠ 0` the two terms cancel.

## Main results

* **family** `TorusEuler.hasDerivWithinAt_affineWavePairing`: for paths `k`, `a` in a real
  Hilbert space with `k' = -Dᵀ k` and `a' = -D a + p k` at a time `t`, for an operator `D` and any
  real `p`, the pairing `k · a` has the derivative `-2 k · D a + p |k|²` at `t`. The derivatives
  are taken within an arbitrary set of times, so the statement holds at the ends of a closed
  interval.
* **family** `TorusEuler.hasDerivWithinAt_affineWavePairing_zero`: if in addition `k(t) ≠ 0` and
  `p = 2 k · D a / |k|²`, the derivative of `k · a` at `t` is zero.

## Relations

`TorusEuler.affineWave_propagation` (`Euler.Torus.Affine.Propagation`) integrates the second
statement to `k · a = 0` on an interval, and `Euler.Torus.Amplification.PhysicalGrowthPropagator`
uses it in the same way for the waves of the amplification. Declarations of this module are
adapted from an earlier Lean development, which the header comment of the file names.

## What stays open

The statements are at one time: that `k · a = 0` holds on an interval once it holds at one time
is `TorusEuler.affineWave_propagation`. The other formula of Subsection 2.1,
`(|a|²)' / 2 = -a · D a`, is not stated in this module.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a k : ℝ → E} {s : Set ℝ} {t : ℝ} {D : E →L[ℝ] E} {p : ℝ}

/-- The derivative of the wave polarization pairing for an arbitrary pressure coefficient. Let
`k` and `a` be paths in a real Hilbert space that have, at the time `t` within a set `s`, the
derivatives `-Dᵀ (k t)` and `-D (a t) + p • k t`, for a bounded operator `D` and a real number
`p`. Then `τ ↦ ⟪k τ, a τ⟫` has the derivative `-2 ⟪k t, D (a t)⟫ + p ‖k t‖²` at `t` within `s`. This
shows which coefficient `p` keeps a wave transverse, and
`hasDerivWithinAt_affineWavePairing_zero` reads it off. The proof is the product rule for the
inner product and the definition of the adjoint. -/
theorem hasDerivWithinAt_affineWavePairing
    (hk : HasDerivWithinAt k (-(D.adjoint (k t))) s t)
    (ha : HasDerivWithinAt a (-(D (a t)) + p • k t) s t) :
    HasDerivWithinAt (fun τ => ⟪k τ, a τ⟫_ℝ)
      (-2 * ⟪k t, D (a t)⟫_ℝ + p * ‖k t‖ ^ 2) s t := by
  refine (hk.inner ℝ ha).congr_deriv ?_
  rw [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- The pressure coefficient in (2.1) makes the pairing derivative vanish. Let `k` and `a` have,
at the time `t` within a set `s`, the derivatives `-Dᵀ (k t)` and
`-D (a t) + (2 ⟪k t, D (a t)⟫ / ‖k t‖²) • k t`, and let `k t ≠ 0`. Then `τ ↦ ⟪k τ, a τ⟫` has the
derivative zero at `t` within `s`. This is the computation `(k · a)' = 0` in the proof of
Lemma 2.1 of the paper, and `affineWave_propagation` integrates it to `k · a = 0` on an
interval. It is `hasDerivWithinAt_affineWavePairing` with this value of the coefficient. -/
theorem hasDerivWithinAt_affineWavePairing_zero
    (hk₀ : k t ≠ 0) (hk : HasDerivWithinAt k (-(D.adjoint (k t))) s t)
    (ha : HasDerivWithinAt a
      (-(D (a t)) + (2 * ⟪k t, D (a t)⟫_ℝ / ‖k t‖ ^ 2) • k t) s t) :
    HasDerivWithinAt (fun τ => ⟪k τ, a τ⟫_ℝ) 0 s t := by
  refine (hasDerivWithinAt_affineWavePairing hk ha).congr_deriv ?_
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk₀))]
  ring

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a k : ℝ → E} {s : Set ℝ} {t : ℝ} {D : E →L[ℝ] E} {p : ℝ}

end

end TorusEuler
