/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public import AffineCore.Cascade.Framework.Operators
public import AffineCore.Cascade.Framework.Periodic

/-!
# Brackets and Jacobians in divergence form, for part C of Lemma 5.6

The slow bracket is a divergence, `brA Ψ Φ = ∂_(a_0) (Φ (-∂_(a_1) Ψ)) + ∂_(a_1) (Φ ∂_(a_0) Ψ)`, and
the `s` mean of the Jacobian is a derivative along `p⊥`, `smean (Js p Ψ Φ) = ∂_(p⊥) smean (∂_s Ψ Φ)`
for `s` periodic factors. These identities write the means of the transport terms of the vorticity
source as derivatives of fluxes in part C of Lemma 5.6.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.SourceMeans

open AffineCore.CascadeClasses

/-- Directional derivatives of a smooth function commute on an open set. -/
theorem lem_5_6_C_dd_comm {U : Set P3} (hU : IsOpen U) {φ : P3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (u v : P3) {x : P3} (hx : x ∈ U) :
    dd u (dd v φ) x = dd v (dd u φ) x := by
  have hcd : ContDiffAt ℝ ∞ φ x := hφ.contDiffAt (hU.mem_nhds hx)
  have hsymm : IsSymmSndFDerivAt ℝ φ x :=
    hcd.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hcd.fderiv_right (m := ∞) (le_of_eq (by simp))).differentiableAt (by simp)
  have key : ∀ a b : P3, dd a (dd b φ) x = fderiv ℝ (fderiv ℝ φ) x a b := by
    intro a b
    change fderiv ℝ (fun y ↦ fderiv ℝ φ y b) x a = _
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hsymm u v

/-- Directional derivatives of a smooth function commute on an open set, as an `EqOn`. -/
theorem lem_5_6_C_dd_comm_eqOn {U : Set P3} (hU : IsOpen U) {φ : P3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (u v : P3) :
    EqOn (dd u (dd v φ)) (dd v (dd u φ)) U :=
  fun _ hx ↦ lem_5_6_C_dd_comm hU hφ u v hx

/-- Product rule for directional derivatives. -/
theorem lem_5_6_C_dd_mul {φ ψ : P3 → ℝ} {x : P3} (hφ : DifferentiableAt ℝ φ x)
    (hψ : DifferentiableAt ℝ ψ x) (v : P3) :
    dd v (fun y ↦ φ y * ψ y) x = dd v φ x * ψ x + φ x * dd v ψ x := by
  have := dd_bilin (ContinuousLinearMap.mul ℝ ℝ) hφ hψ v
  simpa using this

/-- On an open set, `brA Ψ Φ = ∂_(a_0) (Φ (-∂_(a_1) Ψ)) + ∂_(a_1) (Φ ∂_(a_0) Ψ)` for smooth `Ψ`,
`Φ`. -/
private theorem lem_5_6_C_brA_eq_div {U : Set P3} (hU : IsOpen U) {Ψ Φ : P3 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ U) (hΦ : ContDiffOn ℝ ∞ Φ U) {x : P3} (hx : x ∈ U) :
    brA Ψ Φ x = dd (Ltr.a 0).vec (fun y ↦ Φ y * -dd (Ltr.a 1).vec Ψ y) x
      + dd (Ltr.a 1).vec (fun y ↦ Φ y * dd (Ltr.a 0).vec Ψ y) x := by
  have hΦd : DifferentiableAt ℝ Φ x := differentiableAt_of_contDiffOn hU hΦ hx
  have h0 : DifferentiableAt ℝ (dd (Ltr.a 0).vec Ψ) x :=
    differentiableAt_of_contDiffOn hU (contDiffOn_dd hU hΨ _) hx
  have h1 : DifferentiableAt ℝ (fun y ↦ -dd (Ltr.a 1).vec Ψ y) x :=
    (differentiableAt_of_contDiffOn hU (contDiffOn_dd hU hΨ _) hx).neg
  rw [lem_5_6_C_dd_mul hΦd h1, lem_5_6_C_dd_mul hΦd h0, dd_neg,
    lem_5_6_C_dd_comm hU hΨ (Ltr.a 0).vec (Ltr.a 1).vec hx]
  simp only [brA]
  ring

/-- The divergence form of the bracket, as an `EqOn`. -/
private theorem lem_5_6_C_brA_eqOn_div {U : Set P3} (hU : IsOpen U) {Ψ Φ : P3 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ U) (hΦ : ContDiffOn ℝ ∞ Φ U) :
    EqOn (brA Ψ Φ) (fun x ↦ dd (Ltr.a 0).vec (fun y ↦ Φ y * -dd (Ltr.a 1).vec Ψ y) x
      + dd (Ltr.a 1).vec (fun y ↦ Φ y * dd (Ltr.a 0).vec Ψ y) x) U :=
  fun _ hx ↦ lem_5_6_C_brA_eq_div hU hΨ hΦ hx

/-- On an open `s` invariant set, the `s` mean of `brA Ψ Φ` is the slow divergence of the means of
`Φ (-∂_(a_1) Ψ)` and `Φ ∂_(a_0) Ψ`. -/
theorem lem_5_6_C_smean_brA {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {Ψ Φ : P3 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ U) (hΦ : ContDiffOn ℝ ∞ Φ U) {x : P3} (hx : x ∈ U) :
    smean (brA Ψ Φ) x = dd (Ltr.a 0).vec (smean (fun y ↦ Φ y * -dd (Ltr.a 1).vec Ψ y)) x
      + dd (Ltr.a 1).vec (smean (fun y ↦ Φ y * dd (Ltr.a 0).vec Ψ y)) x := by
  have hF0 : ContDiffOn ℝ ∞ (fun y ↦ Φ y * -dd (Ltr.a 1).vec Ψ y) U :=
    hΦ.mul (contDiffOn_dd hU hΨ _).neg
  have hF1 : ContDiffOn ℝ ∞ (fun y ↦ Φ y * dd (Ltr.a 0).vec Ψ y) U :=
    hΦ.mul (contDiffOn_dd hU hΨ _)
  rw [smean_congr hUs (lem_5_6_C_brA_eqOn_div hU hΨ hΦ) hx,
    smean_add (sliceCont_of_contDiffOn hUs (contDiffOn_dd hU hF0 _) hx)
      (sliceCont_of_contDiffOn hUs (contDiffOn_dd hU hF1 _) hx),
    dd_smean_a hU hUs hF0 0 hx, dd_smean_a hU hUs hF1 1 hx]

/-- Product rule for `dperp p` of `∂_s Ψ Φ`. -/
private theorem lem_5_6_C_dperp_dd_s_mul {U : Set P3} (hU : IsOpen U) (p : R2) {Ψ Φ : P3 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ U) (hΦ : ContDiffOn ℝ ∞ Φ U) {x : P3} (hx : x ∈ U) :
    dperp p (fun y ↦ dd Ltr.s.vec Ψ y * Φ y) x
      = dd Ltr.s.vec Ψ x * dperp p Φ x + Φ x * dd Ltr.s.vec (dperp p Ψ) x := by
  have hΨs : DifferentiableAt ℝ (dd Ltr.s.vec Ψ) x :=
    differentiableAt_of_contDiffOn hU (contDiffOn_dd hU hΨ _) hx
  have hΦd : DifferentiableAt ℝ Φ x := differentiableAt_of_contDiffOn hU hΦ hx
  unfold dperp
  rw [lem_5_6_C_dd_mul hΨs hΦd, lem_5_6_C_dd_comm hU hΨ _ Ltr.s.vec hx]
  ring

/-- On an open `s` invariant set, the `s` mean of `Js p Ψ Φ` is `dperp p` of the mean of `∂_s Ψ Φ`,
for smooth `s` periodic `Ψ`, `Φ`. -/
theorem lem_5_6_C_smean_Js {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) (p : R2)
    {Ψ Φ : P3 → ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ U) (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨp : SPeriodic Ψ)
    (hΦp : SPeriodic Φ) {x : P3} (hx : x ∈ U) :
    smean (Js p Ψ Φ) x = dperp p (smean (fun y ↦ dd Ltr.s.vec Ψ y * Φ y)) x := by
  have hΨs : ContDiffOn ℝ ∞ (dd Ltr.s.vec Ψ) U := contDiffOn_dd hU hΨ _
  have hΦs : ContDiffOn ℝ ∞ (dd Ltr.s.vec Φ) U := contDiffOn_dd hU hΦ _
  have hΨq : ContDiffOn ℝ ∞ (dperp p Ψ) U := contDiffOn_dd hU hΨ _
  have hΦq : ContDiffOn ℝ ∞ (dperp p Φ) U := contDiffOn_dd hU hΦ _
  have hJ : smean (Js p Ψ Φ) x = smean (fun y ↦ dd Ltr.s.vec Ψ y * dperp p Φ y) x
      - smean (fun y ↦ dd Ltr.s.vec Φ y * dperp p Ψ y) x :=
    smean_sub (sliceCont_of_contDiffOn hUs (hΨs.mul hΦq) hx)
      (sliceCont_of_contDiffOn hUs (hΦs.mul hΨq) hx)
  have hparts : smean (fun y ↦ dd Ltr.s.vec Φ y * dperp p Ψ y) x
      = -smean (fun y ↦ Φ y * dd Ltr.s.vec (dperp p Ψ) y) x :=
    smean_dd_s_mul hU hUs hΦ hΨq hΦp (hΨp.dd _) hx
  have hcomm : dperp p (smean (fun y ↦ dd Ltr.s.vec Ψ y * Φ y)) x
      = smean (dperp p (fun y ↦ dd Ltr.s.vec Ψ y * Φ y)) x := by
    unfold dperp
    rw [dd_smean hU hUs (hΨs.mul hΦ) (dirA (Mat2.perp p)) hx]
    rfl
  rw [hJ, hparts, sub_neg_eq_add, hcomm,
    smean_congr hUs (fun y hy ↦ lem_5_6_C_dperp_dd_s_mul hU p hΨ hΦ hy) hx,
    smean_add (sliceCont_of_contDiffOn hUs (hΨs.mul hΦq) hx)
      (sliceCont_of_contDiffOn hUs (hΦ.mul (contDiffOn_dd hU hΨq _)) hx)]

end AffineCore.Construction.Cascade.SourceMeans
