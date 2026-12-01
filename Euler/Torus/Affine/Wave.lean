/-
Copyright 2026 Anthropic, PBC
SPDX-License-Identifier: Apache-2.0

Adapted from `CCPoint.Exact.hasFDerivAt_layerField` in
`sources/ccpoint-lean/CCPoint/Exact/Layer.lean`.

Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AffineWave.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The gradient of a plane wave

A plane wave `y ↦ F(k · y) a` in `ℝ³` has a gradient of rank one: at a point `x` it is
`F'(k · x) a ⊗ k`. `TorusEuler.hasFDerivAt_planeWave` is this statement: if `F` has the derivative
`dF` at the phase `k · x`, the wave has at `x` the derivative `v ↦ dF (k · v) a`.
`Euler.Torus.Affine.WaveCurl` computes the curl of the wave from it, and
`Euler.Torus.Affine.ExactAffineEuler` and `Euler.Torus.Launch.StationaryShear` the gradients of
their waves.

## Motivation

What is the gradient of a plane wave `x ↦ F(k · x) a`? It is the rank-one matrix
`F'(k · x) a ⊗ k`. This is the first computation in the proof of Lemma 2.1 of the paper
(Subsection 2.1), and it is the reason why waves are the building blocks of the construction:
with `F'(0) = 1` the gradient at the origin is `a ⊗ k`, a shear of strength `|a| |k|`, while the
velocity has only the size `|a| sup |F|` (Subsection 1.1). So a wave can have a small velocity
and a large gradient. The divergence `F' k · a`, the self-advection `(k · a) F F' a` and the curl
`(k × a) F'` of the wave are read off from this gradient.

## The idea

The phase `x ↦ k · x` is linear, with the derivative `v ↦ k · v`. The chain rule for `F` at the
phase and the multiplication by the fixed vector `a` give the derivative `v ↦ F'(k · x) (k · v) a`.

## Main results

* **lemma** `TorusEuler.hasFDerivAt_planeWave`: for vectors `a`, `k` of `ℝ³` and a real function
  `F` with the derivative `dF` at the phase `k · x`, the field `y ↦ F(k · y) a` has at `x` the
  derivative `v ↦ dF (k · v) a`.

## Relations

`TorusEuler.curl_planeWave` (`Euler.Torus.Affine.WaveCurl`) computes the curl of the wave from
this derivative, `TorusEuler.hasFDerivAt_affineWaveVelocity`
(`Euler.Torus.Affine.ExactAffineEuler`) the gradient of the exact wave over a linear flow, and
`Euler.Torus.Launch.StationaryShear` the gradient of the stationary shear, which is a plane
wave. The declaration of this module is adapted from an earlier Lean development, which the
header comment of the file names.

## What stays open

The statement is the derivative at one point for a profile that is differentiable at the phase
of that point. What the gradient implies for the Euler equations is in
`Euler.Torus.Affine.ExactAffineEuler`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

/-- The spatial derivative used in the affine plane-wave calculation of Lemma 2.1. If the
profile `F` has the derivative `dF` at the phase `⟪k, x⟫`, then the plane wave
`y ↦ F ⟪k, y⟫ • a` has at `x` the derivative `v ↦ (dF * ⟪k, v⟫) • a`, the rank-one matrix
`dF a ⊗ k`. If the profile has slope one at phase zero, the gradient at the origin is `a ⊗ k`,
the shear that amplifies the next wave. The divergence, the curl and the acceleration of the
exact wave and the gradient of the stationary shear are computed from this derivative. It is
the chain rule for the linear phase `y ↦ ⟪k, y⟫`. -/
theorem hasFDerivAt_planeWave (F : ℝ → ℝ) (a k x : EuclideanSpace ℝ (Fin 3))
    (dF : ℝ) (hF : HasDerivAt F dF ⟪k, x⟫_ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => F ⟪k, y⟫_ℝ • a)
      ((dF • innerSL ℝ k).smulRight a) x := by
  have hInner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => ⟪k, y⟫_ℝ)
      (innerSL ℝ k) x :=
    (innerSL ℝ k).hasFDerivAt
  exact (hF.comp_hasFDerivAt x hInner).smul_const a

end TorusEuler
