/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonlinearity.TransportCutoff
public import PDE.Spaces.Sobolev.Evolution.VectorL2Triple
import PDE.Analysis.Normed.Operator.FiniteProduct
import PDE.Spaces.Sobolev.Compactness.Rellich.Topology
import PDE.Spaces.Sobolev.Compactness.RellichKondrachov.BoundedMultiplier
import Upstream.PDEAtlas.Spaces.Sobolev.GraphSpace.Operators.PartialDerivativeLower

/-!
# Transport with coefficients that vanish at infinity is compact from `H²` to `L²`

## Motivation

Is the first-order operator `v ↦ (b·∇) v + c v` compact from `H²` to `L²` on the whole space when
its bounded coefficients vanish at infinity? Hou, Wang and Yang (arXiv:2509.25116v3, p. 17) use
this for `B e^{sL₀}`: "by parabolic smoothing, local Rellich compactness, and decay of these
coefficients".

## The idea

On an `H²` field `w` the transport is a finite sum of terms `a · u`, where `a` is a coefficient
and `u` is either a first derivative of a component of `w` or a component itself, an `H¹`
function that depends boundedly on `w`. If `a` has compact essential support, multiplication by
`a` is compact from `H¹` to `L²` by the theorem of Rellich and Kondrachov. So transport with
coefficients of compact essential support is compact from `H²` to `L²`. Coefficients that vanish
at infinity are limits of such coefficients in the operator norm of the transport
(`exists_vectorMul_cutoff`), and a limit of compact operators is compact.

## Main results

* `scalarTransport_vectorLower` (**all** dimensions and coefficients): the transport of the
  `H¹` field of an `H²` field, written with `H¹` functions.
* `isCompactOperator_transport_comp_vectorLower` (**all** dimensions, all bounded coefficients
  with essential support in one compact set): compact from `H²` to `L²`.
* `CoefficientsVanishAtInfinity.isCompactOperator_transport_comp_vectorLower` (**all**
  dimensions, all coefficients that vanish at infinity): compact from `H²` to `L²`.

## Relations

Uses `RellichKondrachov.isCompactOperator_mulLpLeft_comp_base`, `transport_smul`,
`exists_vectorMul_cutoff` and `wkpCoordinateCLM_singleDerivIndex_lowerOrderCLM` (staged). Used by
`NavierStokes.Selfsimilar.isCompactOperator_transport_comp_gainKernel`: transport after the free
self-similar evolution for a positive time is compact on `L²`.

## What stays open

Nothing in this file. From `H¹` to `L²` the transport is not compact in general, since it has
order one.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

namespace NavierStokes.BoundedTransport

variable {n : ℕ}

/-- **Transport on an `H²` field, written with `H¹` functions.** For `w ∈ H²`, the component `j`
of the transport of its `H¹` field is the sum over `i` of `b i` times the `H¹` function `∂ᵢ wⱼ`
plus `c j i` times the `H¹` function `wᵢ`. -/
theorem scalarTransport_vectorLower (b : Fin n → DerivLp n ∞ Set.univ)
    (c : Fin n → Fin n → DerivLp n ∞ Set.univ) (j : Fin n) (w : VectorH n 2) :
    scalarTransport b c j (vectorLower n 1 w) = ∑ i : Fin n,
      (mulLpLeft (b i) (wkpBaseCoordinateCLM (partialDerivCLM i (w j))) +
        mulLpLeft (c j i) (wkpBaseCoordinateCLM (lowerOrderCLM (Nat.le_succ 1) (w i)))) := by
  rw [scalarTransport_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vectorLower_apply, wkpCoordinateCLM_singleDerivIndex_lowerOrderCLM]
  rfl

/-- **Transport with coefficients of compact essential support is compact from `H²` to `L²`.**
Every term is multiplication by a coefficient after an `H¹` function, which is compact by the
theorem of Rellich and Kondrachov. -/
theorem isCompactOperator_transport_comp_vectorLower {b : Fin n → DerivLp n ∞ Set.univ}
    {c : Fin n → Fin n → DerivLp n ∞ Set.univ} {K : Set (ℝ^n)} (hK : IsCompact K)
    (hb : ∀ i, ∀ᵐ x ∂volume, b i x = 0 ∨ x ∈ K)
    (hc : ∀ j i, ∀ᵐ x ∂volume, c j i x = 0 ∨ x ∈ K) :
    IsCompactOperator ((transport b c).comp (vectorLower n 1)) := by
  -- one component
  have hj (j : Fin n) : IsCompactOperator ((scalarTransport b c j).comp (vectorLower n 1)) := by
    have heq : (scalarTransport b c j).comp (vectorLower n 1) = ∑ i : Fin n,
        ((((mulLpLeft (p := 2) (b i)).comp (wkpBaseCoordinateCLM (n := n) (m := 1) (p := 2)
            (Ω := Set.univ))).comp ((partialDerivCLM i).comp (PiLp.proj 2 _ j))) +
          (((mulLpLeft (p := 2) (c j i)).comp (wkpBaseCoordinateCLM (n := n) (m := 1) (p := 2)
            (Ω := Set.univ))).comp ((lowerOrderCLM (Nat.le_succ 1)).comp
              (PiLp.proj 2 _ i)))) := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [ContinuousLinearMap.comp_apply, scalarTransport_vectorLower, sum_apply]
      rfl
    rw [heq]
    refine Rellich.isCompactOperator_finset_sum _ _ fun i _ ↦ IsCompactOperator.add ?_ ?_
    · exact (RellichKondrachov.isCompactOperator_mulLpLeft_comp_base (by norm_num) (b i) hK
        (hb i)).comp_clm _
    · exact (RellichKondrachov.isCompactOperator_mulLpLeft_comp_base (by norm_num) (c j i) hK
        (hc j i)).comp_clm _
  -- all components
  have hpi := ContinuousLinearMap.isCompactOperator_pi (fun j : Fin n ↦
    (lpEquivZeroOrder (n := n) (p := 2)
      (Ω := Set.univ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((scalarTransport b c j).comp (vectorLower n 1))) fun j ↦ (hj j).clm_comp
          (lpEquivZeroOrder (n := n) (p := 2)
            (Ω := Set.univ)).toContinuousLinearEquiv.toContinuousLinearMap
  exact hpi.clm_comp (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n ↦ W^{0,2}(ℝ^n))).symm.toContinuousLinearMap

/-- **Transport with coefficients that vanish at infinity is compact from `H²` to `L²`.** It is
the limit, in operator norm, of the transports with the coefficients cut off outside large
balls. -/
theorem CoefficientsVanishAtInfinity.isCompactOperator_transport_comp_vectorLower
    {b : Fin n → DerivLp n ∞ Set.univ} {c : Fin n → Fin n → DerivLp n ∞ Set.univ}
    (h : CoefficientsVanishAtInfinity b c) :
    IsCompactOperator ((transport b c).comp (vectorLower n 1)) := by
  -- cutoffs `ψ m` with `‖T - ψ m T‖ ≤ 1/(m+1)`
  have hex (m : ℕ) := exists_vectorMul_cutoff h (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  choose ψ K hK hψ hle using hex
  -- each cut off transport is compact
  have hcomp (m : ℕ) : IsCompactOperator
      (((vectorMul n (ψ m)).comp (transport b c)).comp (vectorLower n 1)) := by
    rw [← transport_smul]
    have hsupp (f : DerivLp n ∞ Set.univ) :
        ∀ᵐ x ∂volume, (ψ m • f : DerivLp n ∞ Set.univ) x = 0 ∨ x ∈ K m := by
      have hsmul := Lp.coeFn_lpSMul (r := ∞) (ψ m) f
      simp only [domainMeasure, Measure.restrict_univ] at hsmul
      filter_upwards [hψ m, hsmul] with x hx hs
      rcases hx with hx | hx
      · left
        rw [hs, Pi.smul_apply', hx, zero_smul]
      · exact Or.inr hx
    exact BoundedTransport.isCompactOperator_transport_comp_vectorLower (hK m) (fun i ↦ hsupp (b i))
      fun j i ↦ hsupp (c j i)
  -- they converge in operator norm
  refine isCompactOperator_of_tendsto (l := atTop) ?_ (Eventually.of_forall hcomp)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  calc ‖((vectorMul n (ψ m)).comp (transport b c)).comp (vectorLower n 1) -
        (transport b c).comp (vectorLower n 1)‖
      = ‖(transport b c - (vectorMul n (ψ m)).comp (transport b c)).comp
          (vectorLower n 1)‖ := by
        rw [← norm_neg, ContinuousLinearMap.sub_comp, neg_sub]
    _ ≤ ‖transport b c - (vectorMul n (ψ m)).comp (transport b c)‖ * ‖vectorLower n 1‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 / ((m : ℝ) + 1) * 1 := by
        refine mul_le_mul (hle m) ?_ (norm_nonneg _) (by positivity)
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
          rw [one_mul]
          exact norm_vectorLower_le u
    _ = 1 / ((m : ℝ) + 1) := mul_one _

end NavierStokes.BoundedTransport
