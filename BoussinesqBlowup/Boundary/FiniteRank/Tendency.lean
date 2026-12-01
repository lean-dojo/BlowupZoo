/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.KernelJets
public import BoussinesqBlowup.Boundary.FiniteRank.Evolution
import PDE.Analysis.Evolution.FiniteRankResponse.Separated

/-!
# The formal time derivative of the finite-rank part

## Motivation

Where does the right side of the evolution equation of the finite-rank part `Ŵ₂` vanish, and how
regular is it in space? It vanishes at every point where all the modes vanish at all times, and
it is `C³` in space when the spatial states of the modes are (step 2 of the outline, the
finite-rank split; the results are used in step 3 for the forcing of the strain pairings;
question `bb-steps`).

## The idea

The right side of Part I (4.21b), the formal time derivative
`T₂(t) = ∑_m a_m(t) F̄_m + ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds + 𝓡(t)` of
`Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`, cancels mode by mode to
`∑_m a_m(t) F̂_m(0) + ∫₀ᵗ a_m(s) ∂_τF̂_m(t - s) ds + 1_{T_m ≤ t} a_m(t - T_m) J_m`
(`FiniteRankData.HasWeakEvolution.tendency_component_eq`). The residual operator `𝓡` contains
`a_m(t) (F̂_m(0) - F̄_m)` and the time integral of `a_m (∂_τ - 𝓛)F̂_m`, so the ranges `F̄_m` and the
integrals of `𝓛F̂_m` drop out. What is left depends on the modes only through their values at the
point.

Neither the linear part nor the residual operator vanishes where the modes do, but this
combination does: at a point where every approximate solution vanishes at all times `τ ≥ 0` (the
origin, and the closed upper half-plane outside the box of the modes) `T₂` vanishes
(`HasWeakEvolution.tendency_component_eq_zero`). With a separated representation of the modes
`T₂` is a finite combination of the spatial states with the coefficients `a_m(t) φ_{mk}(0)`,
`∫₀ᵗ a_m(s) φ'_{mk}(t - s) ds` and `a_m(t - T_m) J_{mk}`
(`FiniteRankData.SeparatedSolution.tendency_component_eq`), hence `C³` in space
(`FiniteRankData.SeparatedSolution.exists_contDiff_tendency`): the time derivatives of the
coefficients separate off a countable set of times.

## Main results

* `FiniteRankData.HasWeakEvolution.tendency_component_eq`: `T₂` in the form without the ranges
  and without `𝓛`, at every point (all finite-rank data with the weak evolution of the modes, all
  coefficients continuous on `[0, t]`).
* `FiniteRankData.HasWeakEvolution.tendency_component_eq_zero`: `T₂` vanishes at every point where
  all approximate solutions vanish at all times `τ ≥ 0` (the same scope).
* `FiniteRankData.SeparatedSolution.tendency_component_eq`: `T₂` as a finite combination of the
  spatial states of a separated representation (all separated representations whose coefficients
  are integrals of their derivatives with one jump, with the hypothesis `SpaceTimeCertificates`).
* `FiniteRankData.SeparatedSolution.exists_contDiff_tendency`: each component of `T₂` is a `C³`
  function of space when the spatial states are `C³` (the same scope).

## Relations

The three terms of `T₂` are `FiniteRankData.rangeForcing`, `FiniteRankData.linearPart` and
`residualOperator` of `FiniteRank/Evolution.lean`. That module proves that `T₂` is the right
time derivative of `Ŵ₂` at every time `t ≥ 0`
(`FiniteRankData.HasWeakEvolution.hasDerivWithinAt_sum_duhamel`); here `T₂` is an expression at
one fixed time. The first theorem is the sum over the modes of
`FiniteRankData.HasWeakEvolution.duhamel_deriv_eq` of that module, and the second theorem is a
corollary of the first. The separated form uses
`FiniteRankData.SeparatedSolution.jump_component_eq` of `FiniteRank/KernelJets.lean` (the
stopping jump is the combination of the jumps of the coefficients) and
`PDE.Analysis.Evolution.integral_smul_eq_sum_smul` of PDEAtlas; the `C³` regularity is a
corollary of the separated form.

`Stability/StrainRegularity.lean` uses the vanishing and the `C³` regularity to bound the forcing
of the strain pairings near the origin and beyond the box of the modes
(`SplitHistory.IsSplit.exists_strainForcing_le`). For 3D Euler,
`EulerBlowup/Boundary/Stability/RemainderTendency.lean` uses the vanishing beyond the box
(`SplitHistory.IsSupportedHistory.finiteRankTendency_eq_zero`). No later module uses the two
identities directly: they enter through the vanishing and the regularity.

## What stays open

The weak evolution of the modes `FiniteRankData.HasWeakEvolution` is a hypothesis of the first
two theorems. It follows from the space-time certificates
(`SpaceTimeCertificates.hasWeakEvolution`): the fields `SpaceTimeSpec.hasDerivWithJump` and
`SpaceTimeSpec.integrableOn_evolutionResidual`, with `SpaceTimeBounds.stoppingTime_pos`. The
separated representation and the time regularity of its coefficients are hypotheses of the last
two theorems; the bundle provides them (`FiniteRankData.Spec.separated`).

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (4.19)-(4.21).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Analysis.Evolution
open scoped Topology Interval

set_option linter.missingDocs true

namespace FiniteRankData

variable {P : FrozenProfile} {D : FiniteRankData}

/-- **The formal time derivative of `Ŵ₂`**, rearranged mode by mode: the right side of (4.21b),
`∑_m a_m(t) F̄_m + ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds + 𝓡(t)`, is
`∑_m a_m(t) F̂_m(0) + ∫₀ᵗ a_m(s) ∂_τF̂_m(t - s) ds + 1_{T_m ≤ t} a_m(t - T_m) J_m` at every
point. The second form contains neither the ranges nor the operator `𝓛`, so at a point it
depends only on the values of the modes there; the vanishing and the regularity of the formal
derivative are proved from it. Proof: in each mode `a_m(t) F̄_m` cancels with the initial mismatch
in `𝓡`, and the integral of `𝓛F̂_m` with the integral of the residual `(∂_τ - 𝓛)F̂_m`
(`HasWeakEvolution.duhamel_deriv_eq`). -/
theorem HasWeakEvolution.tendency_component_eq (hE : D.HasWeakEvolution P)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (j : Fin 3) (x : ℝ^2) :
    (D.rangeForcing P a t + D.linearPart P a t + residualOperator P D a t).component j x =
      ∑ m, (a m t * (D.solution m 0).component j x +
        (∫ s in 0..t, a m s * deriv (fun s ↦ (D.solution m s).component j x) (t - s)) +
        if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * (D.jump m).component j x
        else 0) := by
  have h : D.rangeForcing P a t + D.linearPart P a t + residualOperator P D a t =
      ∑ m, (a m t • D.range P m + duhamel (a m)
        (fun τ ↦ P.linearizedOperator (D.solution m τ) (D.solutionStream m τ)) t +
        D.residualTerm P (fun _ ↦ a m) m t) := by
    simp only [FiniteRankData.rangeForcing, FiniteRankData.linearPart, residualOperator,
      ← Finset.sum_add_distrib]
    rfl
  rw [h, PerturbationState.sum_component, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hE.duhamel_deriv_eq m ht (ha m) j x]
  simp only [smul_eq_mul]

/-- **The formal time derivative of `Ŵ₂` vanishes where the modes do**: if every approximate
solution vanishes at `x` at all times `τ ≥ 0`, the right side of (4.21b) vanishes at `x`. This
holds at the origin and outside the box of the modes. The bound of the forcing of the strain
pairings uses it at these points (`SplitHistory.IsSplit.exists_strainForcing_le`). Proof: every
term of the rearranged form vanishes at `x`: the value at time zero, the time derivative at
positive times, and the jump, by the integrated form of the time derivative at the stopping
time. -/
theorem HasWeakEvolution.tendency_component_eq_zero (hE : D.HasWeakEvolution P)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (j : Fin 3) {x : ℝ^2} (hx : ∀ m τ, 0 ≤ τ → (D.solution m τ).component j x = 0) :
    (D.rangeForcing P a t + D.linearPart P a t + residualOperator P D a t).component j x = 0 := by
  rw [hE.tendency_component_eq ht ha j x]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hd : ∀ τ, 0 < τ → deriv (fun s ↦ (D.solution m s).component j x) τ = 0 := by
    intro τ hτ
    have hev : (fun s ↦ (D.solution m s).component j x) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hτ] with s hs
      exact hx m s (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const]
  have hint : (∫ s in 0..t, a m s * deriv (fun s ↦ (D.solution m s).component j x) (t - s)) =
      0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [Measure.ae_ne volume t] with s hst hs
    rw [uIoc_of_le ht] at hs
    rw [hd (t - s) (sub_pos.2 (lt_of_le_of_ne hs.2 hst)), mul_zero]
  have hJ : (D.jump m).component j x = 0 := by
    have h := (hE.hasDerivWithJump m j x).eq_add _ (hE.stoppingTime_pos m).le
    have hint0 : (∫ r in (0 : ℝ)..D.stoppingTime m,
        deriv (fun s ↦ (D.solution m s).component j x) r) = 0 := by
      refine (intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)).trans
        intervalIntegral.integral_zero
      rw [uIoc_of_le (hE.stoppingTime_pos m).le] at hr
      exact hd r hr.1
    simp only [le_refl, ite_true, hx m _ (hE.stoppingTime_pos m).le, hx m 0 le_rfl, hint0,
      zero_add] at h
    exact h.symm
  rw [hx m 0 le_rfl, hint, hJ]
  simp

namespace SeparatedSolution

/-- **The formal time derivative of `Ŵ₂` in the separated representation**: for spatial states
`G_{mk}`, coefficients `φ_{mk}` with derivatives and jumps `J_{mk}` at the stopping times, the
right side of (4.21b) is `∑_m (a_m(t) F̂_m(0) + ∑_k (∫₀ᵗ a_m(s) φ'_{mk}(t - s) ds) G_{mk} +
1_{T_m ≤ t} a_m(t - T_m) ∑_k J_{mk} G_{mk})` with `F̂_m(0) = ∑_k φ_{mk}(0) G_{mk}`, at every point:
the time derivatives of the coefficients separate off a countable set of times. So at each time
the formal derivative is a finite combination of the spatial states with scalar coefficients,
which gives its regularity in space. Proof: the representation is put into the rearranged form.
Off a countable set of times the time derivative of `F̂_m` at a point is `∑_k φ'_{mk} G_{mk}`,
which is enough under the integral, and the jump of `F̂_m` is `∑_k J_{mk} G_{mk}`
(`jump_component_eq`). -/
theorem tendency_component_eq (R : D.SeparatedSolution) (hR : R.HasCoefficientDerivatives)
    {sd : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    {J : ∀ m, Fin (R.size m) → ℝ}
    (hJ : ∀ m k, HasDerivWithJump (R.coeff m k) (deriv (R.coeff m k)) (D.stoppingTime m) (J m k))
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (j : Fin 3) (x : ℝ^2) :
    (D.rangeForcing P a t + D.linearPart P a t + residualOperator P D a t).component j x =
      ∑ m, (a m t * (∑ k, R.coeff m k 0 * (R.field m k).component j x) +
        (∑ k, (∫ s in 0..t, a m s * deriv (R.coeff m k) (t - s)) *
          (R.field m k).component j x) +
        (if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) else 0) *
          ∑ k, J m k * (R.field m k).component j x) := by
  obtain ⟨S, hS, hdiff⟩ := hR.differentiableAt
  rw [hb.hasWeakEvolution.tendency_component_eq ht ha j x]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h0 : (D.solution m 0).component j x = ∑ k, R.coeff m k 0 * (R.field m k).component j x :=
    congrFun (R.solution_component_eq m 0 j) x
  have hfun : (fun s ↦ (D.solution m s).component j x) =
      fun s ↦ ∑ k, R.coeff m k s * (R.field m k).component j x := by
    funext s; exact congrFun (R.solution_component_eq m s j) x
  have hint : (∫ s in 0..t, a m s * deriv (fun s ↦ (D.solution m s).component j x) (t - s)) =
      ∑ k, (∫ s in 0..t, a m s * deriv (R.coeff m k) (t - s)) * (R.field m k).component j x := by
    have h := integral_smul_eq_sum_smul (K := S ∪ {0}) (hS.union (countable_singleton 0))
      (g := fun τ ↦ deriv (fun s ↦ (D.solution m s).component j x) τ)
      (φ := fun k ↦ deriv (R.coeff m k)) (v := fun k ↦ (R.field m k).component j x)
      (fun τ hτ hτ0 ↦ ?_) ht (fun k ↦ intervalIntegrable_mul_comp_sub ht
        ((hJ m k).integrableOn t) (ha m))
    · simpa only [smul_eq_mul] using h
    · have hτS : τ ∉ S := fun h ↦ hτ (Or.inl h)
      have hτpos : 0 < τ := lt_of_le_of_ne hτ0 fun h ↦ hτ (Or.inr h.symm)
      rw [hfun, deriv_fun_sum fun k _ ↦ ((hdiff m k τ hτpos hτS).mul_const _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [deriv_mul_const (hdiff m k τ hτpos hτS), smul_eq_mul]
  have hjump := R.jump_component_eq hb hR hJ m j x
  rw [h0, hint, hjump]
  split_ifs <;> simp

/-- **The formal time derivative of `Ŵ₂` is `C³` in space**: for a separated representation with
`C³` spatial states it is a finite combination of them (`tendency_component_eq`). Each component
of the right side of (4.21b) at a time `t ≥ 0` agrees at every point with a `C³` function. With
the vanishing at the origin this makes it `O(|y|)` on bounded sets, which the bound of the
forcing of the strain pairings uses (`SplitHistory.IsSplit.exists_strainForcing_le`). Proof: a
finite combination of `C³` functions with constant coefficients is `C³`. -/
theorem exists_contDiff_tendency (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (hR : R.HasCoefficientDerivatives)
    {sd : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (j : Fin 3) :
    ∃ H : ℝ^2 → ℝ, ContDiff ℝ 3 H ∧ ∀ x,
      (D.rangeForcing P a t + D.linearPart P a t + residualOperator P D a t).component j x =
        H x := by
  choose J hJ using hR.hasDerivWithJump
  refine ⟨_, ?_, R.tendency_component_eq hR hb hJ ht ha j⟩
  exact ContDiff.sum fun m _ ↦ ((contDiff_const.mul (ContDiff.sum fun k _ ↦
    contDiff_const.mul (hfield m k j))).add (ContDiff.sum fun k _ ↦
      contDiff_const.mul (hfield m k j))).add (contDiff_const.mul (ContDiff.sum fun k _ ↦
        contDiff_const.mul (hfield m k j)))

end SeparatedSolution

end FiniteRankData

end Boussinesq.BoundaryBlowup
