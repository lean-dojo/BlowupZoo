/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof

/-!
# The mollifier in time and space

The smooth approximation of a perturbation is a convolution in time and space with a kernel `κ_n`,
the product of two normalized bump functions of outer radius `2/(n + 1)` on `ℝ` and on `ℝ³`.
`Breakdown.Coercive.Internal.SmoothApprox.mollify` is this convolution,
`mollify n v σ y = (κ_n * v)(σ, y)`. `Breakdown.Coercive.Internal.SmoothApprox.mollify_smooth` shows
that it is smooth in `(σ, y)` when `v` is locally integrable. The modules whose names begin with
`CoerciveSmoothApprox` use these definitions, and so does
`NavierStokes.Unforced.CertCell.ActuatorPairingGradientDensity`.

## Motivation

The smooth approximation of a perturbation is a convolution in time and space. This module
defines the kernel and the mollification and proves their first properties. It serves the
coercive estimate of a certificate (question `unforced`). The chains coercive, cell and
fractional reach it.

## The idea

`timeBump n` and `spaceBump n` are smooth bump functions centred at the origin of `ℝ` and of
`ℝ³`, with inner radius `1/(n + 1)` and outer radius `2/(n + 1)`. The kernel `κ_n(t, z)` is the
product of the two bumps, each normalized to have integral one. So `κ_n` is smooth and
nonnegative, and its support shrinks to the origin as `n` grows. The mollification of a field
`v(σ, y)` is the convolution `(κ_n * v)(σ, y)` over `ℝ × ℝ³`. It is smooth in `(σ, y)` when `v` is
locally integrable, and it has period one in time when `v` has.

## Main results

* **definition** `Breakdown.Coercive.Internal.SmoothApprox.timeBump`,
  `Breakdown.Coercive.Internal.SmoothApprox.spaceBump`: the two bump functions.
* **definition** `Breakdown.Coercive.Internal.SmoothApprox.kernel`: the product of the two
  normalized bumps, a function on `ℝ × ℝ³`.
* **definition** `Breakdown.Coercive.Internal.SmoothApprox.joint`: a field `v(σ, y)` read as a
  function of the pair `(σ, y)`.
* **definition** `Breakdown.Coercive.Internal.SmoothApprox.mollify`: `mollify n v σ y` is the
  convolution of the kernel with `joint v` at `(σ, y)`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothApprox.kernel_contDiff`,
  `Breakdown.Coercive.Internal.SmoothApprox.kernel_hasCompactSupport`,
  `Breakdown.Coercive.Internal.SmoothApprox.kernel_nonneg`: the kernel is smooth, has compact
  support and is nonnegative.
* **general lemma** `Breakdown.Coercive.Internal.SmoothApprox.mollify_smooth`: for a locally
  integrable `v`, `(σ, y) ↦ mollify n v σ y` is smooth.
* **general lemma** `Breakdown.Coercive.Internal.SmoothApprox.mollify_periodic`: if `v` has period
  one in time, so has `mollify n v`.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof`. That module
has a kernel of its own, `Breakdown.Coercive.Internal.PerturbationFacts.kernel`, which
mollifies in space only. The definitions here are used by all modules whose name begins with
`CoerciveSmoothApprox`, and `mollify` also by
`NavierStokes.Unforced.CertCell.ActuatorPairingGradientDensity`.

The module uses the shared lemma `Breakdown.prodVolume_addInvariant` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

Nothing: the module has definitions and their first properties.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology Convolution
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothApprox

def timeBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity,
    div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

def spaceBump (n : ℕ) : ContDiffBump (0 : Space) :=
  ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity,
    div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

/-- The mollifier kernel `κ_n(t, z)` on `ℝ × ℝ³`: the product of two smooth bumps, in time and in
space, each normalized to have integral one. Both bumps are centred at the origin, with inner radius
`1/(n + 1)` and outer radius `2/(n + 1)`. -/
def kernel (n : ℕ) (z : ℝ × Space) : ℝ :=
  (timeBump n).normed volume z.1 * (spaceBump n).normed volume z.2

/-- A field `v(σ, y)` read as a function of the pair `(σ, y)`. -/
def joint {β : Type*} (v : ℝ → Space → β) (z : ℝ × Space) : β := v z.1 z.2

/-- The mollification of a field `v`: the convolution over `ℝ × ℝ³` of the kernel `kernel n` with
`joint v`, at the point `(σ, y)`. -/
def mollify (n : ℕ) (v : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  (kernel n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] joint v) (σ, y)

theorem kernel_contDiff (n : ℕ) : ContDiff ℝ ∞ (kernel n) :=
  (((timeBump n).contDiff_normed (μ := volume) (n := ⊤)).comp contDiff_fst).mul
    (((spaceBump n).contDiff_normed (μ := volume) (n := ⊤)).comp contDiff_snd)

theorem kernel_hasCompactSupport (n : ℕ) : HasCompactSupport (kernel n) := by
  refine HasCompactSupport.intro
    (((timeBump n).hasCompactSupport_normed (μ := volume)).isCompact.prod
      ((spaceBump n).hasCompactSupport_normed (μ := volume)).isCompact) ?_
  intro z hz
  rw [Set.mem_prod, not_and_or] at hz
  rcases hz with h | h
  · simp [kernel, image_eq_zero_of_notMem_tsupport h]
  · simp [kernel, image_eq_zero_of_notMem_tsupport h]

theorem kernel_nonneg (n : ℕ) (z : ℝ × Space) : 0 ≤ kernel n z :=
  mul_nonneg ((timeBump n).nonneg_normed _) ((spaceBump n).nonneg_normed _)

/-- For a locally integrable `v`, `(σ, y) ↦ mollify n v σ y` is smooth. -/
theorem mollify_smooth (n : ℕ) {v : ℝ → Space → Space} (hv : LocallyIntegrable (joint v) volume) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => mollify n v z.1 z.2) := by
  have := prodVolume_addInvariant
  exact (kernel_hasCompactSupport n).contDiff_convolution_left _ (kernel_contDiff n) hv

/-- If `v` has period one in time, so has `mollify n v`. -/
theorem mollify_periodic (n : ℕ) {v : ℝ → Space → Space} (hp : IsTimePeriodic v) :
    IsTimePeriodic (mollify n v) := by
  intro σ y
  simp only [mollify, convolution_def]
  congr 1
  funext t
  simp only [joint, Prod.fst_sub, Prod.snd_sub]
  rw [show σ + 1 - t.1 = (σ - t.1) + 1 by ring, hp]

end Internal.SmoothApprox

end Coercive

end Breakdown
