/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.CorrectionRegularity
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.AncientMildRegularity

/-!
# Regularity of every order for every forward mild solution of the localized problem

## Motivation

PDEAtlas proves that its ancient correction is a continuous path in vector `Hᵏ` for every `k`
(`exists_correctionLift`). The induction is written for that one path: the correction of the
chosen dichotomy with a datum on one eigenvector. Hou, Wang and Yang (arXiv:2509.25116v3,
p. 20) bootstrap every fixed point, for data in all unstable subspaces: "The smoothing
estimates and (2.30) bootstrap the correction to all spatial Sobolev orders on each
positive-time interval". Does the induction need the path to be that correction?

## The idea

No. The step from order `m + 1` to order `m + 2` uses only that the path `V` is continuous in
vector `Hᵐ⁺¹` on `τ ≤ 0` and solves there the free forward mild equation

`V(τ) = S₀(τ - σ) V(σ) + ∫_σ^τ Π S₀(τ - r) (F(r) + A_m(r) V(r)) dr`, `σ ≤ τ ≤ 0`,

with the cutoff forcing `F` and the operator family `A_m` frozen at `V` (`liftForcing`).
Parabolic smoothing on the half line `τ ≤ 0` (`ancientMild_memSobolev_succ`) gives a continuous
path in vector `Hᵐ⁺²` with the same equation one order higher, whose lowering is `V`. So the
property is stated for any path (`IsForwardLift`), and the induction starts from any path of
order three.

## Main results

* `IsForwardLift` (definition): a continuous path in vector `Hᵐ⁺¹` on `τ ≤ 0` that solves the
  free forward mild equation of the localized problem.
* `isCorrectionLift_iff` (**all** unstable profiles, all radii, all `s`, all orders `m` with
  `3 < 2m`, all paths `V`): PDEAtlas's `IsCorrectionLift` is `IsForwardLift` and the clause
  that the path lowers to the ancient correction.
* `IsForwardLift.succ` (**all** unstable profiles, all radii, all orders `m` with `3 < 2m`, all
  such paths): a path one order higher with the same property, which lowers to the given one.
* `IsForwardLift.exists_lift` (**all** such paths of order three, all `k`): a path in vector
  `Hᵏ⁺³` with the property that lowers to the given path.

## Relations

`IsCorrectionLift D R s m hm V` of PDEAtlas is `IsForwardLift D R m hm V` together with the
clause that `V` lowers to the ancient correction (`isCorrectionLift_iff`). When this file moves
to PDEAtlas, `IsCorrectionLift` is defined through `IsForwardLift`. PDEAtlas's
`IsCorrectionLift.succ` is the case of `IsForwardLift.succ` for that path (proved again in
`scripts/Section2Relations.lean`). `IsForwardLift.succ` is a case of the staged
`NavierStokes.Selfsimilar.ancientMild_memSobolev_succ`, with PDEAtlas's
`continuousOn_correctionOperator` and `vectorLower_correctionOperator`. Used by
`NavierStokes.Nonuniqueness.Exact.exists_sobolev_lift_of_datum`.

## What stays open

The cutoff is the explicit one of PDEAtlas (`cutoffForcing`, `cutoffCoefficient`), at every
radius `R`. The same induction for every localization of the far field, the cutoff with a
Bogovskii operator included, is `UnstableProfile.Localization.IsCorrectionLift.succ`
(`Localized/CorrectionRegularity`). Both steps are cases of `ancientMild_memSobolev_succ`. The
two definitions stay apart: this one also covers the radius `R = 0`, where the remainder is
zero and the datum is the whole far field (`localizationRemainder_radius_zero`), and that one
covers every localization. For `R < 0` the decomposition of PDEAtlas is the one of the radius
`-R` (`localizationRemainder_abs`), which `UnstableProfile.explicitLocalization` covers.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness

variable (D : UnstableProfile) (R : ℝ)

/-- **A forward mild solution of the localized problem in vector `Hᵐ⁺¹`** on `τ ≤ 0`: a
continuous path `V` there with, for `σ ≤ τ ≤ 0`,

`V(τ) = S₀(τ - σ) V(σ) + ∫_σ^τ Π S₀(τ - r) (F(r) + A_m(r) V(r)) dr`,

with the free self-similar evolution `S₀`, the cutoff forcing `F` and the operator family `A_m`
frozen at `V` in vector `Hᵐ` (`liftForcing`). -/
def IsForwardLift (m : ℕ) (hm : (3 : ℝ) < 2 * m) (V : ℝ → VectorH 3 (m + 1)) : Prop :=
  ContinuousOn V (Iic 0) ∧
    ∀ σ τ, σ ≤ τ → τ ≤ 0 → V τ = vectorSelfsimilarHeat 3 (m + 1) (τ - σ).toNNReal (V σ) +
      ∫ r in σ..τ, projectedSelfsimilarHeatGainKernel 3 m (τ - r) (liftForcing D R m hm V r)

variable {D R}

/-- **PDEAtlas's lift of the ancient correction is a forward mild solution that lowers to the
ancient correction**: `IsCorrectionLift` is `IsForwardLift` with that clause. -/
theorem isCorrectionLift_iff {s : ℝ} {m : ℕ} {hm : (3 : ℝ) < 2 * m}
    {V : ℝ → VectorH 3 (m + 1)} :
    IsCorrectionLift D R s m hm V ↔ IsForwardLift D R m hm V ∧
      ∀ τ ≤ 0, vectorLowerOrderCLM (three_le_succ_of_three_lt_two_mul hm) (V τ) =
        ancientLift D.dichotomy.η (ancientCorrection D R s) τ :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2⟩⟩

/-- **One step of the bootstrap.** A forward mild solution in vector `Hᵐ⁺¹` is the lowering of
a forward mild solution in vector `Hᵐ⁺²`.

Proof: parabolic smoothing on the half line (`ancientMild_memSobolev_succ`) for the operator
family of the correction equation: on each interval `[σ, 0]` there is a path in `Hᵐ⁺²` on
`(σ, 0]`, and the paths of different `σ` agree, because lowering the order is injective. -/
theorem IsForwardLift.succ {m : ℕ} {hm : (3 : ℝ) < 2 * m} {V : ℝ → VectorH 3 (m + 1)}
    (hV : IsForwardLift D R m hm V) :
    ∃ W : ℝ → VectorH 3 (m + 2), IsForwardLift D R (m + 1) (three_lt_two_mul_succ hm) W ∧
      ∀ τ ≤ 0, vectorLower 3 (m + 1) (W τ) = V τ := by
  obtain ⟨hVc, hVeq⟩ := hV
  have hm' := three_lt_two_mul_succ hm
  obtain ⟨W, hWc, hWlow, hWeq⟩ := ancientMild_memSobolev_succ
    (A₀ := correctionOperator D R m hm) (A := correctionOperator D R (m + 1) hm')
    (f := cutoffForcing D R (m + 1)) (fun r _ ↦ vectorLower_correctionOperator D R hm hm' r)
    (continuous_cutoffForcing D R (m + 1)).continuousOn hVc
    (continuousOn_correctionOperator D R hm ((vectorLower 3 m).continuous.comp_continuousOn hVc))
    (continuousOn_correctionOperator D R hm' hVc)
    (fun σ τ hστ hτ ↦ by
      simp only [vectorLower_cutoffForcing]
      exact hVeq σ τ hστ hτ)
  exact ⟨W, ⟨hWc, hWeq⟩, hWlow⟩

/-- **The bootstrap** (Hou, Wang and Yang, p. 20: "bootstrap the correction to all spatial
Sobolev orders"), for every forward mild solution of order three: for every `k` it is the
lowering of a forward mild solution in vector `Hᵏ⁺³`. In particular it takes values in `Hᵏ⁺³` at
every `τ ≤ 0`, continuously in `τ`. -/
theorem IsForwardLift.exists_lift {hm : (3 : ℝ) < 2 * (2 : ℕ)} {V : ℝ → VectorH 3 3}
    (hV : IsForwardLift D R 2 hm V) (k : ℕ) :
    ∃ (W : ℝ → VectorH 3 (k + 2 + 1)) (hk : (3 : ℝ) < 2 * (k + 2 : ℕ)),
      IsForwardLift D R (k + 2) hk W ∧
      ∀ τ ≤ 0, vectorLowerOrderCLM (three_le_succ_of_three_lt_two_mul hk) (W τ) = V τ := by
  induction k with
  | zero => exact ⟨V, hm, hV, fun τ _ ↦ vectorLowerOrderCLM_refl_apply _⟩
  | succ k ih =>
    obtain ⟨W, hk, hW, hlow⟩ := ih
    obtain ⟨W', hW', hlow'⟩ := hW.succ
    refine ⟨W', three_lt_two_mul_succ hk, hW', fun τ hτ ↦ ?_⟩
    rw [← hlow τ hτ, ← hlow' τ hτ, vectorLower, vectorLowerOrderCLM_trans_apply]

end NavierStokes.Nonuniqueness
