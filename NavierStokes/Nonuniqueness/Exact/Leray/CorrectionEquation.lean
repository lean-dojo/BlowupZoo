/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.Laplacian.Dilation
public import PDE.Fluid.NavierStokes.Nonuniqueness.CorrectionJointRegularity
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.CorrectionJointRegularity
public import Upstream.PDEAtlas.Spaces.Sobolev.Fractional.Integer.ClassicalDilation

/-!
# (2.27): the equation of the correction in similarity variables

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 17:

> In similarity coordinates, the equation for `U_cor` reads
> `∂_τ U_cor = L_Ũ U_cor + L_far U_cor + F + N(U_cor, U_cor)`, (2.27)
> where we use the definition of `L_Ũ` in (1.9) and define the linear, quadratic, and residue
> terms as `L_far f := -Π(U_cut·∇f + f·∇U_cut)`, `N(f, g) := -Π(f·∇g)`,
> `F := -Π(U_cut·∇U_cut + Ũ·∇U_cut + U_cut·∇Ũ)`.

## Motivation

The correction is built as a fixed point of the Duhamel formula (2.30), and the staged chain of
PDEAtlas proves the equation of every correction of every localization in physical variables,
`∂ₜ u_cor = Δ u_cor + Π g`. Does every correction solve the differential equation (2.27) that
the paper prints, in similarity variables?

## The idea

Yes, at every point. The physical correction is `u_cor(t, x) = t^{-1/2} U_cor(log t, x/√t)`, so
`U_cor(τ, ξ) = e^{τ/2} u_cor(e^τ, e^{τ/2} ξ)`. The staged chain shows that `u_cor` is jointly `C¹`
on `(0, 1) × ℝ³` with `∂ₜ u_cor = Δ u_cor + Π g`. The chain rule along the curve `τ ↦ (e^τ, e^{τ/2}
ξ)` gives

`∂_τ U_cor = ½ U_cor + ½ ξ·∇U_cor + e^{3τ/2} (Δ u_cor + Π g)(e^τ, e^{τ/2} ξ)`.

The Laplacian scales by `e^{-3τ/2}`, and so does the forcing: `g(t) = t⁻¹ P_{log t} G(log t)`
with the physical map `P_τ v = e^{-τ/2} v(e^{-τ/2} ·)` and the forcing `G` in similarity
variables. The factors cancel, and

`∂_τ U_cor = ΔU_cor + ½(1 + ξ·∇)U_cor + Π G(τ)`.

The projected forcing is `Π G = F + L_far U_cor - Π(Ũ·∇U_cor + U_cor·∇Ũ) - Π(U_cor·∇U_cor)`
(`leraySobolev_liftForcing`). With `L_Ũ = Δ + ½(1 + ξ·∇) - Π(Ũ·∇ · + · ·∇Ũ)` of (1.9) this is
(2.27).

## Main results

* `classicalRepresentativeCLM_physicalMap` (**all** fields in vector `Hᵏ`, `3 < 2(k - 1)`): the
  continuous representative of `P_τ v` is `e^{-τ/2} v(e^{-τ/2} ·)`.
* `leraySobolev_liftForcing` (**all** localizations, all orders `m` with `3 < 2m`, all paths):
  the four terms of the right side of (2.27) that are not `L₀ U_cor`.
* `hasDerivAt_correctionField` (**all** unstable profiles, all localizations, all corrections; every
  `τ < 0`, every point `ξ`, every component): the correction is differentiable in `τ` and solves
  (2.27). The fixed points of all unstable modes with the cutoff of the paper are a case
  (`IsLocalization.isCorrection_of_fixedPoint`).

## Readings

* The equation is stated pointwise, for the smooth field `U_cor(τ, ·)`. The term `ξ·∇U_cor` is
  not bounded on a Sobolev space, so (2.27) is not an equation between paths in one fixed `Hᵏ`.
* The terms with `Π` are read through their continuous representatives in `H⁴`.

## Relations

Uses the staged `hasDerivAt_physicalCorrectionField` and
`contDiffOn_one_physicalCorrectionField` of `UnstableProfile.Localization` (the equation in
physical variables and the joint regularity), `ContDiffAt.laplacian_comp_const_smul`, and the
staged `classicalRepresentativeCLM_dilationWkpCLM`. The mild form of (2.27) is the clause
`eq_forward` of `UnstableProfile.Localization.IsCorrection` and `IsCorrectionLift` (the forward
form with the free evolution). The family of PDEAtlas is the case
`UnstableProfile.Localization.isCorrection_ancientCorrection`.

## What stays open

The equation at `τ = 0`, where the derivative in `τ` is one-sided, is not stated. In physical
variables the one-sided equation at `t = 1` is
`UnstableProfile.Localization.hasDerivWithinAt_physicalCorrection_Ioc`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev Laplacian

open NavierStokes.Nonuniqueness.UnstableProfile

namespace NavierStokes.Nonuniqueness.Exact

variable {D : UnstableProfile} {L : D.Localization} {Uc : ℝ → VectorH 3 3}

/-- **The physical map on continuous representatives.** For `v` in vector `Hᵏ` with
`3 < 2(k - 1)`, the continuous representative of the `j`-th component of
`P_τ v = e^{-τ/2} v(e^{-τ/2} ·)` at `x` is `e^{-τ/2}` times the representative of `v j` at
`e^{-τ/2} x`. -/
theorem classicalRepresentativeCLM_physicalMap {k : ℕ} (hk : ((3 : ℕ) : ℝ) < 2 * ((k : ℝ) - 1))
    (τ : ℝ) (v : VectorH 3 k) (j : Fin 3) (x : ℝ^3) :
    classicalRepresentativeCLM hk (physicalMap k τ v j) x =
      physicalFactor τ * classicalRepresentativeCLM hk (v j) (physicalFactor τ • x) := by
  rw [physicalMap_apply, PiLp.smul_apply, map_smul, vectorDilation_apply,
    smul_apply, smul_eq_mul, classicalRepresentativeCLM_dilationWkpCLM]

variable (L) in
/-- **The right side of (2.27) without `L₀`.** The Leray projection of the forcing
`G = F + (L_far - B - (V·∇)) V` of the forward mild equation of a path `V` is

`Π G = F + L_far V - Π(B V) - Π((V·∇)V)`,

with the forcing `F` and the coefficient `L_far` of the cutoff (both solenoidal), the transport
`B V = Ũ·∇V + V·∇Ũ` of the linearization at the profile and the convection `(V·∇)V`. These are
the terms `F`, `L_far U_cor`, the part `-Π(Ũ·∇U_cor + U_cor·∇Ũ)` of `L_Ũ U_cor`, and
`N(U_cor, U_cor)` of (2.27). -/
theorem leraySobolev_liftForcing (m : ℕ) (hm : (3 : ℝ) < 2 * m) (V : ℝ → VectorH 3 (m + 1))
    (τ : ℝ) :
    leraySobolev 3 m (L.liftForcing m hm V τ) =
      L.cutoffForcing m τ + L.cutoffCoefficient m τ (V τ) -
        leraySobolev 3 m ((D.profileCoefficientBounds m).transport (V τ)) -
        leraySobolev 3 m (mixedConvection m hm (vectorLower 3 m (V τ)) (V τ)) := by
  simp only [Localization.liftForcing, Localization.correctionOperator, sub_apply, map_add, map_sub,
    Localization.leraySobolev_cutoffForcing, Localization.leraySobolev_cutoffCoefficient]
  abel

/-- **(2.27): the equation of the correction in similarity variables**, p. 17, for every
correction of every localization. At every time `τ < 0` and every point `ξ ∈ ℝ³`, each
component of the correction `U_cor(τ, ξ)` is differentiable in `τ`, and

`∂_τ U_cor = ΔU_cor + ½(U_cor + ξ·∇U_cor) + Π G(τ)`,

where `G` is the forcing in similarity variables and `Π G` is evaluated through its continuous
representative in `H⁴`. By `leraySobolev_liftForcing`,
`Π G = F + L_far U_cor - Π(Ũ·∇U_cor + U_cor·∇Ũ) - Π(U_cor·∇U_cor)`, so the right side is
`L_Ũ U_cor + L_far U_cor + F + N(U_cor, U_cor)`: the correction solves the differential
equation that the paper prints, not only its Duhamel form.

Proof: the chain rule for `U_cor(τ, ξ) = e^{τ/2} u_cor(e^τ, e^{τ/2} ξ)`, with the equation of
`u_cor` in physical variables and the scaling of the Laplacian and of the forcing. -/
theorem hasDerivAt_correctionField (hUc : L.IsCorrection Uc) {τ : ℝ} (hτ : τ < 0)
    (ξ : ℝ^3) (j : Fin 3) :
    HasDerivAt (fun τ' ↦ Localization.correctionField Uc τ' ξ j)
      (Δ (fun y ↦ Localization.correctionField Uc τ y j) ξ +
        1 / 2 * (Localization.correctionField Uc τ ξ j +
          fderiv ℝ (fun y ↦ Localization.correctionField Uc τ y j) ξ ξ) +
        classicalRepresentativeCLM (three_lt_two_mul_succ_sub_one
            (by norm_num : (3 : ℝ) < 2 * ((3 : ℕ) : ℝ)))
          (leraySobolev 3 (3 + 1) (L.liftForcing (3 + 1) (three_lt_two_mul_succ (by norm_num))
            (L.correctionLift Uc (3 + 1) (three_lt_two_mul_succ (by norm_num))) τ) j) ξ) τ := by
  have hm : (3 : ℝ) < 2 * ((3 : ℕ) : ℝ) := by norm_num
  have hk := three_lt_two_mul_succ_sub_one hm
  set U : ℝ^3 → ℝ := fun y ↦ Localization.correctionField Uc τ y j with hUdef
  set a := Real.exp (τ / 2) with ha
  set t := Real.exp τ with ht
  have ha0 : 0 < a := Real.exp_pos _
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr hτ
  have hta : t = a * a := by rw [ht, ha, ← Real.exp_add, add_halves]
  have hsqrt : ∀ σ : ℝ, Real.sqrt (Real.exp σ) = Real.exp (σ / 2) := fun σ ↦ by
    rw [show Real.exp σ = Real.exp (σ / 2) * Real.exp (σ / 2) by rw [← Real.exp_add, add_halves],
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hfac : physicalFactor τ = a⁻¹ := by rw [physicalFactor, Real.exp_neg]
  have hUC : ContDiff ℝ (⊤ : ℕ∞) U :=
    (contDiff_piLp 2).mp (Localization.contDiff_correctionField hUc hτ.le) j
  have hUd : Differentiable ℝ U := hUC.differentiable (by simp)
  have hcancel : a⁻¹ • a • ξ = ξ := by rw [smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]
  -- the `j`-th component of the physical correction is jointly `C¹`
  set f : ℝ × ℝ^3 → ℝ := fun p ↦
    ((Real.sqrt p.1)⁻¹ • Localization.correctionField Uc (Real.log p.1) ((Real.sqrt p.1)⁻¹ • p.2)) j
    with hf
  have hfC : ContDiffOn ℝ 1 f (Ioo 0 1 ×ˢ univ) :=
    (contDiffOn_piLp 2).mp (Localization.contDiffOn_one_physicalCorrectionField hUc) j
  have hmem : (t, a • ξ) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3)) := ⟨⟨ht0, ht1⟩, mem_univ _⟩
  have hfd : HasFDerivAt f (fderiv ℝ f (t, a • ξ)) (t, a • ξ) :=
    ((hfC.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)).differentiableAt
      (by norm_num)).hasFDerivAt
  set f' := fderiv ℝ f (t, a • ξ) with hf'
  have hslice : ∀ x' : ℝ^3, f (t, x') = a⁻¹ * U (a⁻¹ • x') := fun x' ↦ by
    simp only [hf, hUdef, ht, hsqrt, Real.log_exp, PiLp.smul_apply, smul_eq_mul, ← ha]
  -- the chain rule along `τ' ↦ (e^{τ'}, e^{τ'/2} ξ)`
  have hexp : HasDerivAt (fun τ' : ℝ ↦ Real.exp (τ' / 2)) (a * (1 / 2)) τ :=
    ((hasDerivAt_id τ).div_const 2).exp
  have hcurve : HasDerivAt (fun τ' : ℝ ↦ (Real.exp τ', Real.exp (τ' / 2) • ξ))
      (t, (a * (1 / 2)) • ξ) τ :=
    (Real.hasDerivAt_exp τ).prodMk (hexp.smul_const ξ)
  have hprod : HasDerivAt
      (fun τ' : ℝ ↦ Real.exp (τ' / 2) * f (Real.exp τ', Real.exp (τ' / 2) • ξ))
      (a * (1 / 2) * f (t, a • ξ) + a * f' (t, (a * (1 / 2)) • ξ)) τ := by
    have h := hfd.comp_hasDerivAt τ hcurve
    exact hexp.mul h
  have hfun : (fun τ' ↦ Localization.correctionField Uc τ' ξ j) =
      fun τ' : ℝ ↦ Real.exp (τ' / 2) * f (Real.exp τ', Real.exp (τ' / 2) • ξ) := by
    funext τ'
    simp only [hf, hsqrt, Real.log_exp, PiLp.smul_apply, smul_eq_mul]
    rw [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul, ← mul_assoc,
      mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  rw [hfun]
  refine hprod.congr_deriv ?_
  -- the derivative of `f` along the curve: its time part and its space part
  have hsplit : f' (t, (a * (1 / 2)) • ξ) = t * f' (1, 0) + f' (0, (a * (1 / 2)) • ξ) := by
    have h : ((t, (a * (1 / 2)) • ξ) : ℝ × ℝ^3) = t • (1, 0) + (0, (a * (1 / 2)) • ξ) := by
      simp
    rw [h, map_add, map_smul, smul_eq_mul]
  -- the time part: the equation in physical variables
  have htime : f' (1, 0) = a⁻¹ * (a⁻¹ ^ 2 * Δ U ξ) +
      t⁻¹ * (a⁻¹ * classicalRepresentativeCLM hk
        (leraySobolev 3 (3 + 1) (L.liftForcing (3 + 1) (three_lt_two_mul_succ hm)
          (L.correctionLift Uc (3 + 1) (three_lt_two_mul_succ hm)) τ) j) ξ) := by
    have hline : HasDerivAt (fun t' : ℝ ↦ ((t', a • ξ) : ℝ × ℝ^3)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (a • ξ))
    have h₁ : HasDerivAt (fun t' : ℝ ↦ f (t', a • ξ)) (f' (1, 0)) t := by
      have h := hfd.comp_hasDerivAt t hline
      exact h
    rw [h₁.unique (Localization.hasDerivAt_physicalCorrectionField hUc ⟨ht0, ht1⟩ (a • ξ) j)]
    congr 1
    · -- the Laplacian of the dilated field
      have hfun' : (fun y : ℝ^3 ↦ ((Real.sqrt t)⁻¹ • Localization.correctionField Uc (Real.log t)
          ((Real.sqrt t)⁻¹ • y)) j) = a⁻¹ • fun y ↦ U (a⁻¹ • y) := by
        funext y
        exact hslice y
      have hU2 : ContDiffAt ℝ 2 U (a⁻¹ • a • ξ) :=
        (hUC.of_le (by simp)).contDiffAt
      have hcomp : ContDiffAt ℝ 2 (fun y ↦ U (a⁻¹ • y)) (a • ξ) :=
        ContDiffAt.comp (a • ξ) hU2 (contDiff_const_smul a⁻¹).contDiffAt
      rw [hfun', InnerProductSpace.laplacian_smul a⁻¹ hcomp,
        hU2.laplacian_comp_const_smul a⁻¹, hcancel, smul_eq_mul, smul_eq_mul]
    · -- the forcing in similarity variables
      have h₂ : leraySobolev 3 (3 + 1) (L.physicalForcing Uc 3 hm t) =
          t⁻¹ • physicalMap (3 + 1) τ (leraySobolev 3 (3 + 1) (L.liftForcing (3 + 1)
            (three_lt_two_mul_succ hm)
            (L.correctionLift Uc (3 + 1) (three_lt_two_mul_succ hm)) τ)) := by
        rw [Localization.physicalForcing, map_smul, leraySobolev_physicalMap, ht, Real.log_exp]
      rw [h₂, PiLp.smul_apply, map_smul (classicalRepresentativeCLM hk), smul_apply, smul_eq_mul,
        classicalRepresentativeCLM_physicalMap, hfac, hcancel]
  -- the space part: the derivative of the slice
  have hspace : f' (0, (a * (1 / 2)) • ξ) = a⁻¹ * (1 / 2 * fderiv ℝ U ξ ξ) := by
    have h₁ : HasFDerivAt (fun x' : ℝ^3 ↦ f (t, x'))
        (f'.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^3))) (a • ξ) :=
      hfd.comp (a • ξ) (hasFDerivAt_prodMk_right t (a • ξ))
    have h₂ : HasFDerivAt (fun x' : ℝ^3 ↦ f (t, x'))
        (a⁻¹ • (fderiv ℝ U (a⁻¹ • a • ξ)).comp (a⁻¹ • ContinuousLinearMap.id ℝ (ℝ^3)))
        (a • ξ) := by
      have h₃ : HasFDerivAt (fun x' : ℝ^3 ↦ U (a⁻¹ • x'))
          ((fderiv ℝ U (a⁻¹ • a • ξ)).comp (a⁻¹ • ContinuousLinearMap.id ℝ (ℝ^3))) (a • ξ) :=
        (hUd _).hasFDerivAt.comp (a • ξ) ((hasFDerivAt_id (a • ξ)).const_smul a⁻¹)
      exact (h₃.const_smul a⁻¹).congr_of_eventuallyEq (Eventually.of_forall hslice)
    have h₄ := congrArg (fun L : ℝ^3 →L[ℝ] ℝ ↦ L ((a * (1 / 2)) • ξ)) (h₁.unique h₂)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h₄
    rw [h₄, hcancel, smul_smul, ← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul, map_smul,
      smul_eq_mul]
  rw [hsplit, htime, hspace, hslice, hcancel, hta]
  field_simp
  ring

end NavierStokes.Nonuniqueness.Exact
