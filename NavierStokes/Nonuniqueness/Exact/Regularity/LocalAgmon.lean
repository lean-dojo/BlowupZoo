/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Localization.Bogovskii
public import PDE.Spaces.Sobolev.Inequalities.Agmon.DyadicAnnulus

/-!
# The local Agmon inequality of Step 3

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes equation*, arXiv:2509.25116v3, Section 2.1, proof of
Proposition 4, "Step 3: Dyadic rescaling and decay" (p. 16), and the outline on p. 5 ("A dyadic
Agmon estimate then yields the quantitative decay").

## Motivation

Step 3 turns the weighted `L²` bounds of Step 2 into the pointwise decay
`|U_near(ξ)| = O(|ξ|⁻²)`. It quotes "the local Agmon inequality on `A₁`". Which inequality is
that, and with which powers of `R` does it come back to the annulus `A_R = {R < |ξ| < 2R}`?

## The idea

The paper sets `v(y) = U_near(R y)` on `A₁ = {1 < |y| < 2}` and writes (p. 16)

`‖U_near‖_{L∞(A_R)} = ‖v‖_{L∞(A₁)} ≤ C (‖v‖_{L²(A₁)} + ‖∇v‖_{L²(A₁)}^{1/2} ‖∇²v‖_{L²(A₁)}^{1/2})
  = C (R^{-3/2} ‖U_near‖_{L²(A_R)} + ‖∇U_near‖_{L²(A_R)}^{1/2} ‖∇²U_near‖_{L²(A_R)}^{1/2})`.

The inequality in the middle is Agmon's inequality on the fixed annulus `A₁`. The last equality
is a change of variables: the function brings `R^{-3/2}`, and the powers `R^{-1/2}` and `R^{1/2}`
of the two derivatives cancel.

## Main results

* `agmon_annulus` (all `R > 0`, all `C²` fields on `ℝ³`, all points of `A_R`): the first and the
  last term of the display, with a constant independent of `R`.
* `local_agmon` (all `C²` fields on `ℝ³`, all points of `A₁`): the inequality on `A₁`.

## Relations

`agmon_annulus` is `PDE.Analysis.exists_norm_le_dyadicAnnulus` for fields with values in `ℝ³`,
and `local_agmon` is its case `R = 1`. The existing proof of level 8 does not use either: it has
no rate of decay.

## What stays open

The conclusion `‖U_near‖_{L∞(A_R)} ≤ C R⁻²` of Step 3 needs the weighted bounds of Step 2,
`‖U_near‖_{L²(A_R)} ≤ C R⁻¹` and `‖∇ᵏ U_near‖_{L²(A_R)} ≤ C R⁻²` for `k = 1, 2`, and is not in
this module.

## Readings

* The inequality is stated for `C²` fields on the whole space, with all norms over the annulus.
  The paper applies it to `v(y) = U_near(R y)`, which is smooth on `ℝ³`. Fields in
  `W^{2,2}(A₁)` that do not extend are not covered.
* `‖∇v‖` and `‖∇²v‖` are the `L²` norms of the operator norms of the Fréchet derivatives. They
  are equivalent to the norms with the sum over the components; the factor goes into `C`.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NavierStokes.Nonuniqueness.Exact

/-- **The dyadic Agmon estimate** (arXiv:2509.25116v3, p. 16, Step 3 of the proof of
Proposition 4, the display after "The local Agmon inequality on `A₁` implies"; announced on p. 5).
There is a constant `C` such that, for every `R > 0`, every `C²` field `U` on `ℝ³` and every `ξ`
in `A_R = {R < |ξ| < 2R}`,

`|U(ξ)| ≤ C (R^{-3/2} ‖U‖_{L²(A_R)} + ‖∇U‖_{L²(A_R)}^{1/2} ‖∇²U‖_{L²(A_R)}^{1/2})`.

The constant does not depend on `R`. This is why the weighted bounds of Step 2 give a rate: with
`‖U‖_{L²(A_R)} ≲ R⁻¹` and `‖∇ᵏU‖_{L²(A_R)} ≲ R⁻²` the right side is `O(R^{-5/2} + R⁻²)`.

The proof rescales to `A₁`, where the function minus its mean is extended to the whole space
and Agmon's inequality on `ℝ³` applies. -/
theorem agmon_annulus :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ U : ℝ^3 → ℝ^3, ContDiff ℝ 2 U → ∀ ξ ∈ annulus R,
      ‖U ξ‖ ≤ C * (R ^ (-(3 / 2) : ℝ) * lpNorm U 2 (volume.restrict (annulus R)) +
        √(lpNorm (fderiv ℝ U) 2 (volume.restrict (annulus R))) *
          √(lpNorm (fderiv ℝ (fderiv ℝ U)) 2 (volume.restrict (annulus R)))) := by
  obtain ⟨C, hC, h⟩ := PDE.Analysis.exists_norm_le_dyadicAnnulus (F := ℝ^3)
  exact ⟨C, hC, fun R hR U hU ξ hξ ↦ h R hR U hU ξ hξ.1 hξ.2⟩

/-- **The local Agmon inequality on `A₁`** (arXiv:2509.25116v3, p. 16, Step 3 of the proof of
Proposition 4: "The local Agmon inequality on `A₁` implies …"). There is a constant `C` such
that every `C²` field `v` on `ℝ³` satisfies, at every `y` with `1 < |y| < 2`,

`|v(y)| ≤ C (‖v‖_{L²(A₁)} + ‖∇v‖_{L²(A₁)}^{1/2} ‖∇²v‖_{L²(A₁)}^{1/2})`.

It is the case `R = 1` of `agmon_annulus`. -/
theorem local_agmon :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ^3 → ℝ^3, ContDiff ℝ 2 v → ∀ y ∈ annulus 1,
      ‖v y‖ ≤ C * (lpNorm v 2 (volume.restrict (annulus 1)) +
        √(lpNorm (fderiv ℝ v) 2 (volume.restrict (annulus 1))) *
          √(lpNorm (fderiv ℝ (fderiv ℝ v)) 2 (volume.restrict (annulus 1)))) := by
  obtain ⟨C, hC, h⟩ := agmon_annulus
  refine ⟨C, hC, fun v hv y hy ↦ ?_⟩
  have h1 := h 1 one_pos v hv y hy
  rwa [Real.one_rpow, one_mul] at h1

end NavierStokes.Nonuniqueness.Exact
