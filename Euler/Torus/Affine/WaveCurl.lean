/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/WaveCurl.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.Wave
public import Euler.Torus.Limit.CurlProjection
public import Euler.Torus.Statement
public import Mathlib.Tactic.FinCases

/-!
# The curl of a plane wave

The curl of a plane wave `y ↦ F(k · y) a` in `ℝ³` is `(k × a) F'(k · x)`, so a wave with `F'(0) = 1`
has the vorticity `k × a` at the origin. `TorusEuler.curl_planeWave` proves the formula at a point
`x` for a real function `F` with the derivative `dF` at the phase `k · x`: the curl there is
`dF • cross3 k a`. No other module uses it. `Euler.Torus.Flow.WaveDivergence` and seven more use
`TorusEuler.curlOfDerivative_smul`, which takes a scalar factor out of a curl.

## Motivation

What is the vorticity of a plane wave? After Lemma 2.1 the paper records the formula
`curl (a F(k · x)) = (k × a) F'(k · x)` (Subsection 2.1). With `F'(0) = 1` a wave has the
vorticity `k × a` at the origin, of size `|k| |a| = σ` when `k` and `a` are perpendicular. This
is the quantity that blows up in Theorem 1.1: the lower bound for the vorticity of the solution
at the origin comes from the strength `σ` of a wave (Subsection 8.2). This module proves the
formula.

## The idea

The gradient of the wave is `F'(k · x) a ⊗ k`. The curl is a linear function of the gradient,
and the curl of the rank-one matrix `a ⊗ k` is `k × a`.

## Main results

* **lemma** `TorusEuler.curl_planeWave`: for vectors `a`, `k` of `ℝ³` and a real function `F`
  with the derivative `dF` at the phase `k · x`, the curl of `y ↦ F(k · y) a` at `x` is
  `dF (k × a)`.
* **lemma** `TorusEuler.curlOfDerivative_smul`: the curl of a real multiple of a derivative is
  the multiple of the curl.

## Relations

The gradient of the wave is `TorusEuler.hasFDerivAt_planeWave` (`Euler.Torus.Affine.Wave`), and
the curl of a rank-one matrix is `TorusEuler.coordinateCurl_rankOne`
(`Euler.Torus.Limit.CurlProjection`), with the cross product `TorusEuler.cross3` of that module.
The curl is `TorusEuler.curl` of `Euler.Torus.Statement`. No other module uses `curl_planeWave`:
it records the formula of the paper. `curlOfDerivative_smul` is used where a scalar factor is
taken out of a curl, in `Euler.Torus.Flow.WaveDivergence`,
`Euler.Torus.Hierarchy.LinearRelayBounds`, `Euler.Torus.Launch.LaterWaveHierarchyInput` and
`Euler.Torus.Limit.TerminalIntegrals`.

## What stays open

The formula is at one point of `ℝ³`. The lower bound for the vorticity of the solution at the
origin is not proved here: it is in `Euler.Torus.Limit.CurlProjection` and
`Euler.Torus.Limit.InductiveVorticityBounds`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

/-- The curl read off from a derivative is homogeneous: `curlOfDerivative (c • D)` is `c` times
`curlOfDerivative D`. With `curlOfDerivative_add` the curl is a linear function of the
derivative, which is used when a cutoff or another scalar factor is taken out of a curl. Each
coordinate of the curl is a difference of two entries of the derivative. -/
theorem curlOfDerivative_smul (c : ℝ) (D : Vec3 →L[ℝ] Vec3) :
    curlOfDerivative (c • D) = c • curlOfDerivative D := by
  ext i
  fin_cases i <;> simp [curlOfDerivative, mul_sub]

/-- The spatial curl of the affine plane-wave perturbation in §2.1. If the profile `F` has the
derivative `dF` at the phase `⟪k, x⟫`, then the curl of `y ↦ F ⟪k, y⟫ • a` at `x` is
`dF • cross3 k a`, that is `(k × a) F'(k · x)`. If the profile has slope one at phase zero, the
wave has the vorticity `k × a` at the origin, of size `|k| |a|` when `k` and `a` are
perpendicular. The growth of this quantity gives the blowup. No other module uses the theorem:
it records the formula of the paper. The curl is linear in the derivative `dF a ⊗ k` of the
wave, and the curl of the rank-one matrix `a ⊗ k` is `k × a`. -/
theorem curl_planeWave (F : ℝ → ℝ) (a k x : Vec3) (dF : ℝ)
    (hF : HasDerivAt F dF ⟪k, x⟫_ℝ) :
    curl (fun y => F ⟪k, y⟫_ℝ • a) x = dF • cross3 k a := by
  rw [curl, (hasFDerivAt_planeWave F a k x dF hF).fderiv]
  have h : ((dF • innerSL ℝ k).smulRight a) = dF • (innerSL ℝ k).smulRight a := by
    ext y
    simp [smul_smul]
  rw [h, curlOfDerivative_smul]
  exact congrArg (dF • ·) (coordinateCurl_rankOne a k)

end TorusEuler
