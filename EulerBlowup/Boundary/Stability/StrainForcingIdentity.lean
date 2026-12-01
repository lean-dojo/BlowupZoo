/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.TwoPointBounds
public import EulerBlowup.Boundary.Stability.StrainScalars

/-!
# The right derivative of `W₁` against the modified Boussinesq system

## Motivation

The strain scalars of the Euler energy are compared with those of the modified Boussinesq
system through the difference `∂ₜ⁺W₁ - T^B`. Which pointwise formula does this difference
have, in terms that the inner comparisons bound? (step 4 of the Euler outline, the comparison
of Part I, Sections 6.4.4-6.4.9; question `bb-euler`)

## The idea

The strain scalars of `E_{4,m}` are forced by the pairings of `∂ₜ⁺W₁ⱼ - T^B_j`, where `T^B` is
the right side of the modified Boussinesq system (5.103) at the Euler state (Chen and Hou,
Part I, Section 6.4.9). This module writes that difference pointwise as the comparison forcing
of the one-point estimates minus the transport of `W₁` by the velocity difference,

`∂ₜ⁺W₁ⱼ - T^B_j = Comp_j - Δv·∇W₁ⱼ`,

at every point of the open quadrant off the line `C_l x₁ = 1`, so almost everywhere. The
Boussinesq profile is a numerical approximation: its residual is part of `T^B` and of `Comp`,
and only the Euler terms minus the Boussinesq terms are left.

The Euler right side `T^E` of the equation of `W₁` is the Boussinesq right side plus the
transport of `W₁` by `c̄_l x + ū^N + U` plus `Comp`. The material derivative gives
`T^E_j = DW₁ⱼ[V] + ∂ₜ⁺W₁ⱼ` with the transport field `V = c_l x + u_tot`, and
`V = c̄_l x + ū^N + U + Δv`.

## Main results

* `SplitHistory.IsSupportedHistory.ae_remainderDeriv_sub_modifiedTendency`: the identity
  `∂ₜ⁺W₁ⱼ - T^B_j = Comp_j - DW₁ⱼ[Δv]` almost everywhere on the quadrant, at every time of
  `(0, T₀)` with finite `E_{4,m}`, for all half-plane streams `ψ₁` of `ω₁` and `ψ` of `ω` (all
  supported histories with `4 L < ν`, `L` the support of the modes).
* `SplitHistory.IsSupportedHistory.remainderDeriv_sub_modifiedTendency`: the identity at every
  point of the quadrant off `C_l x₁ = 1`.
* `SplitHistory.IsComparisonPoint.remainderDeriv_sub_modifiedTendency`: the identity at a
  comparison point, for every half-plane stream `ψ₁` of `ω₁`, given the material derivative at
  the point.
* `SplitHistory.IsSupportedHistory.remainderTendency_component_eq`: the material derivative,
  `T^E_j = DW₁ⱼ[V] + ∂ₜ⁺W₁ⱼ` with the transport field `V`, at every point of the quadrant.

## Relations

The comparison forcing `SplitHistory.comparisonForcing`, the velocity difference
`SplitHistory.velocityDifference`, the comparison points and
`SplitHistory.IsComparisonPoint.remainderTendency_component` are in `ForcingComparison.lean`.
The right side `T^B` is `FrozenProfile.modifiedTendency`
(`BoussinesqBlowup/Boundary/Stability/StrainOde.lean`), with `modifiedSystem_eq`
(`BoussinesqBlowup/Boundary/Stability/ModifiedSystem.lean`). The right derivative
`SplitHistory.remainderDeriv` of `W₁` is defined in `StrainScalars.lean` and its tendency
`SplitHistory.remainderTendency` in `RemainderTendency.lean`.

`StrainForcingComparison.lean` uses the identity almost everywhere to bound the strain
pairings. No other module uses this one.

## What stays open

Nothing in this module beyond the hypotheses `P.Spec` and the bundle `Certificates P D B`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.103), (6.89),
  Sections 6.4.4-6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

namespace SplitHistory

variable {S : SplitHistory} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}

/-- **The material derivative of `W₁`**: at every time of `(0, T₀)` and every point of the open
quadrant, `T^E_j = DW₁ⱼ[V] + ∂ₜ⁺W₁ⱼ` with the transport field `V = c_l x + u_tot`. Inside the
radius `1/(8 C_l)` the particle field is `V`; beyond `2 S(t)`, `W₁` vanishes near the point. -/
theorem IsSupportedHistory.remainderTendency_component_eq
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) (ht : t ∈ Ioo 0 S.horizon) {x : ℝ^2}
    (hx : x ∈ quadrant) (j : Fin 3) :
    (S.remainderTendency P D χ ν t).component j x =
      fderiv ℝ ((S.remainder t).component j) x (transportField S.sol S.scale S.cl t x) +
        (S.remainderDeriv P D χ ν t).component j x := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have htL : t ∈ lifeSpan T := Icc_subset_lifeSpan hT htI
  obtain ⟨L, hL, hLv⟩ := h.hasFDerivWithinAt_remainder hP C.spaceTime hν hν0
    (h.hasFiniteRankEvolution C) hA hT hv ht hx j
  -- the spatial slice
  have hsp : HasFDerivAt (fun y ↦ (S.remainder t).component j y)
      (L.comp ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0)) x := by
    have hg : HasFDerivAt (fun y : ℝ^2 ↦ (y, t)) ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hmaps : MapsTo (fun y : ℝ^2 ↦ (y, t)) quadrant (quadrant ×ˢ Ici t) :=
      fun y hy ↦ ⟨hy, mem_Ici.2 le_rfl⟩
    exact (hL.comp x hg.hasFDerivWithinAt hmaps).hasFDerivAt (isOpen_quadrant.mem_nhds hx)
  -- the time slice
  have htm : HasDerivWithinAt (fun τ ↦ (S.remainder τ).component j x)
      (L ((0 : ℝ^2), (1 : ℝ))) (Ici t) t := by
    have hg : HasDerivWithinAt (fun τ : ℝ ↦ (x, τ)) ((0 : ℝ^2), (1 : ℝ)) (Ici t) t :=
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    exact hL.comp_hasDerivWithinAt t hg fun τ hτ ↦ ⟨hx, hτ⟩
  have h01 : L ((0 : ℝ^2), (1 : ℝ)) = (S.remainderDeriv P D χ ν t).component j x :=
    (uniqueDiffWithinAt_Ici t).eq_deriv _ htm
      (h.hasDerivWithinAt_remainderDeriv hP C ht (show x ∈ upperHalfPlane from hx.2) j)
  have hsplit : ∀ w : ℝ^2, L (w, 1) =
      fderiv ℝ ((S.remainder t).component j) x w + (S.remainderDeriv P D χ ν t).component j x := by
    intro w
    have hw : ((w, (1 : ℝ)) : ℝ^2 × ℝ) = (w, 0) + (0, 1) := by ext <;> simp
    rw [hw, map_add, h01, hsp.fderiv]
    simp
  rw [← hLv, hsplit]
  -- the particle field against the transport field
  by_cases hxR : ‖x‖ < 1 / (8 * S.scale t)
  · rw [hv.eq_transportField t htL x (le_of_lt hx.2) hxR]
  · -- beyond `2 S(t)` the component vanishes near `x`
    push Not at hxR
    have hxS : 2 * S.support t < ‖x‖ := (h.two_mul_support_lt htI).trans_le hxR
    have hU : IsOpen ({y : ℝ^2 | 0 < y 1} ∩ {y | 2 * S.support t < ‖y‖}) :=
      (isOpen_lt continuous_const (show Continuous fun y : ℝ^2 ↦ y 1 by fun_prop)).inter
        (isOpen_lt continuous_const continuous_norm)
    have hev : (S.remainder t).component j =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds ⟨hx.2, hxS⟩] with y hy
      exact h.remainder_eq_zero C.spaceTime hν hν0 htI hy.1 hy.2 j
    rw [hev.fderiv_eq]
    simp

/-- **`∂ₜ⁺W₁ - T^B` at a comparison point**, Part I, Sections 6.4.4-6.4.9: for every half-plane
stream `ψ₁` of `ω₁`, if the material derivative `T^E_j = DW₁ⱼ[V] + ∂ₜ⁺W₁ⱼ` holds at the point,
then `∂ₜ⁺W₁ⱼ - T^B_j = Comp_j - DW₁ⱼ[Δv]`, with the comparison forcing `Comp` and the velocity
difference `Δv`. The Euler right side is the Boussinesq right side plus the transport of `W₁` by
`c̄_l x + ū^N + U` plus `Comp` (`remainderTendency_component`), the Boussinesq right side is `T^B`
(`modifiedSystem_eq`, with the stream `ψ - ψ₂` of `ω₁`, which agrees with `ψ₁` on the closed
upper half-plane), and `V = c̄_l x + ū^N + U + Δv`. -/
theorem IsComparisonPoint.remainderDeriv_sub_modifiedTendency (hP : P.Spec) {ψ : ℝ^2 → ℝ}
    {x : ℝ^2} (h : S.IsComparisonPoint P D χ ν ψ t x) {ψ₁ : ℝ^2 → ℝ}
    (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁) (j : Fin 3)
    (hmat : (S.remainderTendency P D χ ν t).component j x =
      fderiv ℝ ((S.remainder t).component j) x (transportField S.sol S.scale S.cl t x) +
        (S.remainderDeriv P D χ ν t).component j x) :
    (S.remainderDeriv P D χ ν t).component j x -
        P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
          (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ j x =
      (S.comparisonForcing P D χ ν ψ t).component j x -
        fderiv ℝ ((S.remainder t).component j) x (S.velocityDifference P ψ t x) := by
  have hx0 : 0 ≤ x 1 := le_of_lt h.mem
  have hH : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem h.mem
  have hT := h.remainderTendency_component hP j
  have hms := hP.modifiedSystem_eq D.approx (S.remainder t) (S.finiteRankPart P D χ ν t)
    (residualOperator P D (S.coefficient P D χ ν) t) (fun y ↦ ψ y - S.modeStream t y) ψ
    h.remainderStrain hP.streamStrain_poissonErrorRemainderStream h.mem h.differentiable₁
    h.differentiable₂ j
  have hbad := P.modifiedBadTerm_component_congr D.approx (S.remainder t)
    (hψ₁.eqOn h.remainderStream) hx0 j
  obtain ⟨hV0, hV1⟩ := h.transportField_apply hP
  have hw : ∀ i : Fin 2, partialDerivWithin i ((S.remainder t).component j) {y | 0 ≤ y 1} x =
      (∂[i] ((S.remainder t).component j)) x := fun i ↦ partialDerivWithin_of_mem_nhds i hH
  have hadv : advectiveDerivativeWithin P.numericalTransport ((S.remainder t).component j)
      {y | 0 ≤ y 1} x = fderiv ℝ ((S.remainder t).component j) x (P.numericalTransport x) := by
    rw [advectiveDerivativeWithin, fderivWithin_of_mem_nhds hH]
  have hTB : P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
      (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ j x =
      (P.linearizedOperator (S.remainder t) (fun y ↦ ψ y - S.modeStream t y) -
        strainAtOrigin (S.remainder t).omega • P.strainRange -
        ∑ i, D.approx.functional i (S.remainder t).omega • P.modeRange D.approx i +
        nonlinearTerm (S.remainder t + S.finiteRankPart P D χ ν t) ψ + P.residual -
        ∑ k, P.nonlinearFunctional (S.remainder t + S.finiteRankPart P D χ ν t) k •
          nonlinearRange k -
        residualOperator P D (S.coefficient P D χ ν) t).component j x := by
    rw [hms, FrozenProfile.modifiedTendency, h.split]
    simp only [PerturbationState.add_component, PerturbationState.sub_component, Pi.add_apply,
      Pi.sub_apply, hbad]
  rw [hTB]
  rw [show (S.remainderDeriv P D χ ν t).component j x =
    (S.remainderTendency P D χ ν t).component j x -
      fderiv ℝ ((S.remainder t).component j) x (transportField S.sol S.scale S.cl t x) by
    rw [hmat]; ring]
  rw [hT, hadv]
  simp only [transportTerm, hw, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two, hV0, hV1]
  ring

/-- **`∂ₜ⁺W₁ - T^B` off the line `C_l x₁ = 1`**: at every time of `(0, T₀)` with finite
`E_{4,m}`, for half-plane streams `ψ₁` of `ω₁` and `ψ` of `ω`, at every point of the open
quadrant with `C_l x₁ ≠ 1`, `∂ₜ⁺W₁ⱼ - T^B_j = Comp_j - DW₁ⱼ[Δv]`. -/
theorem IsSupportedHistory.remainderDeriv_sub_modifiedTendency
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) (ht : t ∈ Ioo 0 S.horizon)
    (hE : S.energy P χ ν t ≠ ⊤) {ψ₁ ψ : ℝ^2 → ℝ}
    (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {x : ℝ^2} (hx : x ∈ quadrant)
    (hcx : S.scale t * x 1 ≠ 1) (j : Fin 3) :
    (S.remainderDeriv P D χ ν t).component j x -
        P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
          (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ j x =
      (S.comparisonForcing P D χ ν ψ t).component j x -
        fderiv ℝ ((S.remainder t).component j) x (S.velocityDifference P ψ t x) :=
  (h.isComparisonPoint hP C hν0 (Ioo_subset_Icc_self ht) hE hψ hx.2
    hcx).remainderDeriv_sub_modifiedTendency hP hψ₁ j
    (h.remainderTendency_component_eq hP C hν hν0 ht hx j)

/-- **`∂ₜ⁺W₁ - T^B` almost everywhere on the quadrant**: the identity of
`remainderDeriv_sub_modifiedTendency` holds off the line `x₁ = 1/C_l`, which is null. The strain
pairings are integrals over the quadrant, so this form is the one that
`StrainForcingComparison.lean` uses. -/
theorem IsSupportedHistory.ae_remainderDeriv_sub_modifiedTendency
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) (ht : t ∈ Ioo 0 S.horizon)
    (hE : S.energy P χ ν t ≠ ⊤) {ψ₁ ψ : ℝ^2 → ℝ}
    (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) (j : Fin 3) :
    ∀ᵐ x ∂(volume.restrict quadrant),
      (S.remainderDeriv P D χ ν t).component j x -
          P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
            (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
            j x =
        (S.comparisonForcing P D χ ν ψ t).component j x -
          fderiv ℝ ((S.remainder t).component j) x (S.velocityDifference P ψ t x) := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hc : 0 < S.scale t :=
    hA.solution.scale_pos t (Icc_subset_lifeSpan hT (Ioo_subset_Icc_self ht))
  have hbase : ∀ᵐ p : Fin 2 → ℝ ∂volume, p 1 ≠ (S.scale t)⁻¹ :=
    Measure.ae_eval_ne (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 1 _
  have hline : ∀ᵐ y : ℝ^2 ∂volume, y 1 ≠ (S.scale t)⁻¹ :=
    (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving.ae hbase
  filter_upwards [ae_restrict_of_ae hline, ae_restrict_mem isOpen_quadrant.measurableSet]
    with x hx1 hx
  refine h.remainderDeriv_sub_modifiedTendency hP C hν hν0 ht hE hψ₁ hψ hx (fun hcx ↦ hx1 ?_) j
  field_simp
  linarith

end SplitHistory

end Euler.BoundaryBlowup
