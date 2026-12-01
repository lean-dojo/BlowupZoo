/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.Generator
public import Upstream.PDEAtlas.Analysis.Evolution.Semigroup.Duhamel.CompactPerturbation
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.ProfileCompact

/-!
# `B e^{sL₀}` and `e^{tL_Ũ} - e^{tL₀}` are compact

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, p. 17:

> By (2.5) and Proposition 3, both `Ũ` and `∇Ũ` are bounded and vanish at infinity. For each
> `s > 0`, `B e^{sL₀}` is compact on `L²_σ`, by parabolic smoothing, local Rellich compactness,
> and decay of these coefficients. Moreover, `‖B e^{sL₀}‖_{L²→L²} ≲ s^{-1/2}`, `0 < s ≤ 1`. The
> Duhamel formula and the integrability of this bound at `s = 0` show that `e^{tL_Ũ} - e^{tL₀}`
> is compact for every `t > 0`.

## Motivation

`Exact.Leray.Spectrum` takes the compactness of `e^{tL_Ũ} - e^{tL₀}` at `t = 1` from PDEAtlas, which
proves it by its own route. Are the two printed claims theorems: `B e^{sL₀}` is compact for
every `s > 0`, and the difference of the evolutions is compact for every `t > 0`, by the
paper's argument?

## The idea

`B e^{sL₀}` is the Leray projection after the transport `v ↦ (Ũ·∇) v + (v·∇) Ũ` after the free
evolution for the time `s`. The coefficients `Ũ`, `∇Ũ` vanish at infinity, the free evolution
maps `L²` into `H²`, and from `H²` to `L²` such a transport is compact by the theorem of Rellich
and Kondrachov (`isCompactOperator_transport_comp_gainKernel`, staged).

For the difference, the Duhamel formula on all of `L²` is
`e^{tL_Ũ} z - e^{tL₀} z = ∫₀ᵗ e^{(t-s)L_Ũ} B e^{sL₀} z ds` (`Exact.Leray.Generator`). The integrand
is at most `K s^{-1/2} ‖z‖`, and `B e^{(θ+r)L₀} = B e^{θL₀} e^{rL₀}`. So the integral over `[0, θ]`
is small in norm and the integral over `[θ, t]` takes its values in a compact set
(`StronglyContinuousSemigroup.isCompactOperator_of_duhamel`, staged).

## Main results

All for **all** unstable profiles `D` of PDEAtlas, on complex vector `L²`.

* `isCompactOperator_perturbationFree` (all `s > 0`): `B e^{sL₀}` is compact.
* `perturbationFree_add` (all `θ > 0`, `r ≥ 0`): `B e^{(θ+r)L₀} = B e^{θL₀} e^{rL₀}`.
* `isCompactOperator_linearizedSemigroup_sub`, `isCompactOperator_clm_sub` (all `t > 0`):
  `e^{tL_Ũ} - e^{tL₀}` is compact.

## Readings

* The operators act on all of complex vector `L²`; `L²_σ` is an invariant subspace
  (`Exact.Leray.Solenoidal`), and the restriction of a compact operator is compact.

## Relations

`isCompactOperator_clm_one_sub` of `Exact.Leray.Spectrum` is the case `t = 1`, proved there from
PDEAtlas's `isCompactOperator_profileSemigroup_sub`; `essGrowthBound_le` uses that case only.
Uses `realOrbit_linearizedSemigroup_eq_integral`,
`intervalIntegrable_linearizedSemigroup_perturbationFree`,
`exists_norm_linearizedSemigroup_perturbationFree_le` of `Exact.Leray.Generator` and PDEAtlas's
`UnstableProfile.coefficientsVanishAtInfinity`.

## What stays open

Nothing in this file.
-/

@[expose] public noncomputable section

open PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution
open PDE.Analysis.Evolution.StronglyContinuousSemigroup HeatEquation.WholeSpace
open NavierStokes.Selfsimilar SobolevSpace SobolevSpace.GraphSpace IncompressibleFlow
open scoped NNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable (D : Nonuniqueness.UnstableProfile)

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- **"For each `s > 0`, `B e^{sL₀}` is compact"** (p. 17), on complex vector `L²`. The free
evolution maps `L²` into `H²`, and the transport with the coefficients `Ũ`, `∇Ũ`, which vanish
at infinity, is compact from `H²` to `L²`. -/
theorem isCompactOperator_perturbationFree {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (perturbationFree D s) := by
  have h1 := isCompactOperator_transport_comp_gainKernel D.coefficientsVanishAtInfinity hs
  have heq : (firstOrder D ∘L vectorSelfsimilarHeatGainKernel 3 0 s) ∘L
      (vectorLpEquivZeroOrder 3).toContinuousLinearEquiv.toContinuousLinearMap =
      -((((vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        leraySobolev 3 0) ∘L ((BoundedTransport.transport D.transportCoefficients
          D.stretchingCoefficients).comp (vectorSelfsimilarHeatGainKernel 3 0 s))) ∘L
        (vectorLpEquivZeroOrder 3).toContinuousLinearEquiv.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun x ↦ by
      simp [firstOrder]
  rw [perturbationFree, heq]
  exact isCompactOperator_complexify (((h1.clm_comp
    ((vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      leraySobolev 3 0)).comp_clm
    (vectorLpEquivZeroOrder 3).toContinuousLinearEquiv.toContinuousLinearMap).neg)

/-- **`B e^{(θ+r)L₀} = B e^{θL₀} e^{rL₀}`** for `θ > 0` and `r ≥ 0`: the free evolution for the
time `r`, then the smoothing step of length `θ`, then `B`. -/
theorem perturbationFree_add {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) (z : Complexification L2) :
    perturbationFree D (θ + r) z = perturbationFree D θ (freeSemigroup r.toNNReal z) := by
  have h (x : L2) : firstOrder D (vectorSelfsimilarHeatGainKernel 3 0 (θ + r)
      (vectorLpEquivZeroOrder 3 x)) =
      firstOrder D (vectorSelfsimilarHeatGainKernel 3 0 θ (vectorLpEquivZeroOrder 3
        (((vectorSelfsimilarHeatSemigroup 3 0).conj (vectorLpEquivZeroOrder 3).symm)
          r.toNNReal x))) := by
    rw [vectorSelfsimilarHeatGainKernel_add hθ hr, conj_apply,
      LinearIsometryEquiv.apply_symm_apply, vectorSelfsimilarHeatSemigroup_apply]
    rfl
  refine Complexification.ext ?_ ?_
  · rw [re_perturbationFree, re_perturbationFree, h]
    rfl
  · rw [im_perturbationFree, im_perturbationFree, h]
    rfl

/-- **"`e^{tL_Ũ} - e^{tL₀}` is compact for every `t > 0`"** (p. 17), on complex vector `L²`.
The Duhamel formula writes the difference as `∫₀ᵗ e^{(t-s)L_Ũ} B e^{sL₀} ds`; each `B e^{sL₀}` is
compact, and the bound `K s^{-1/2}` is integrable at `s = 0`. -/
theorem isCompactOperator_linearizedSemigroup_sub {t : ℝ≥0} (ht : 0 < t) :
    IsCompactOperator (linearizedSemigroup D t - freeSemigroup t) := by
  obtain ⟨K, hK, hle⟩ := exists_norm_linearizedSemigroup_perturbationFree_le D t
  refine isCompactOperator_of_duhamel (linearizedSemigroup D) freeSemigroup
    (F := fun s ↦ (perturbationFree D s).restrictScalars ℝ) (t := t) (c := K)
    (NNReal.coe_pos.mpr ht) hK (fun z ↦ ?_)
    (fun z ↦ intervalIntegrable_linearizedSemigroup_perturbationFree D z t.coe_nonneg)
    (fun z s hs hst ↦ hle t le_rfl z s hs hst)
    (fun θ r hθ hr z ↦ perturbationFree_add D hθ hr z)
    (fun θ hθ ↦ isCompactOperator_perturbationFree D hθ)
  have hform := realOrbit_linearizedSemigroup_eq_integral D z t.coe_nonneg
  rw [realOrbit_coe, realOrbit_coe] at hform
  rw [sub_apply, hform, add_sub_cancel_left]
  rfl

/-- **"`e^{tL_Ũ} - e^{tL₀}` is compact for every `t > 0`"** (p. 17), for the complex-linear
operators of the two evolutions. `isCompactOperator_clm_one_sub` is the case `t = 1`. -/
theorem isCompactOperator_clm_sub {t : ℝ≥0} (ht : 0 < t) :
    IsCompactOperator ((isComplexLinear_linearizedSemigroup D).clm t -
      isComplexLinear_freeSemigroup.clm t) :=
  isCompactOperator_linearizedSemigroup_sub D ht

end NavierStokes.Nonuniqueness.Exact
