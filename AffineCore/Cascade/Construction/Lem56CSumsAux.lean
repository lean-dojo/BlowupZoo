/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

import AffineCore.Cascade.Framework.Operators
public import AffineCore.Cascade.Construction.Lem56CDivAux
import AffineCore.Cascade.Construction.Lem56CMeansAux

/-!
# `s` means of sums of Jacobians and brackets

Sums over levels of the mean identities of `AffineCore.Cascade.Construction.Lem56CDivAux`: the `s`
mean of a finite sum of Jacobians is `dperp p` of a sum of means, and the `s` mean of a finite sum
of brackets is a slow divergence. They produce the fluxes of the vorticity source in part C of
Lemma 5.6.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.SourceMeans

open AffineCore.CascadeClasses

/-- A directional derivative of a finite sum is the sum of the derivatives at points of
differentiability. -/
private theorem lem_5_6_C_dd_sum {ι : Type} (s : Finset ι) {f : ι → P3 → ℝ} {x : P3}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : P3) :
    dd v (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, dd v (f i) x := by
  simp only [dd]
  rw [fderiv_fun_sum h, FunLike.coe_sum, Finset.sum_apply]

/-- On an open `s` invariant set, the `s` mean of `∑ Js p Ψ_i Φ_i` is `dperp p` of
`∑ smean (∂_s Ψ_i Φ_i)`. -/
theorem lem_5_6_C_smean_sum_Js {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) (p : R2)
    {ι : Type} (s : Finset ι) {Ψ Φ : ι → P3 → ℝ} (hΨ : ∀ i ∈ s, ContDiffOn ℝ ∞ (Ψ i) U)
    (hΦ : ∀ i ∈ s, ContDiffOn ℝ ∞ (Φ i) U) (hΨp : ∀ i ∈ s, SPeriodic (Ψ i))
    (hΦp : ∀ i ∈ s, SPeriodic (Φ i)) {x : P3} (hx : x ∈ U) :
    smean (fun y ↦ ∑ i ∈ s, Js p (Ψ i) (Φ i) y) x
      = dperp p (fun y ↦ ∑ i ∈ s, smean (fun z ↦ dd Ltr.s.vec (Ψ i) z * Φ i z) y) x := by
  have hpot : ∀ i ∈ s, ContDiffOn ℝ ∞ (smean (fun z ↦ dd Ltr.s.vec (Ψ i) z * Φ i z)) U :=
    fun i hi ↦ contDiffOn_smean hU hUs ((contDiffOn_dd hU (hΨ i hi) _).mul (hΦ i hi))
  have hJ : ∀ i ∈ s, ContDiffOn ℝ ∞ (Js p (Ψ i) (Φ i)) U := fun i hi ↦
    ((contDiffOn_dd hU (hΨ i hi) _).mul (contDiffOn_dd hU (hΦ i hi) _)).sub
      ((contDiffOn_dd hU (hΦ i hi) _).mul (contDiffOn_dd hU (hΨ i hi) _))
  unfold dperp
  rw [lem_5_6_C_dd_sum s (fun i hi ↦ differentiableAt_of_contDiffOn hU (hpot i hi) hx),
    lem_5_6_C_smean_sum s (fun i hi ↦ sliceCont_of_contDiffOn hUs (hJ i hi) hx)]
  exact Finset.sum_congr rfl
    (fun i hi ↦ lem_5_6_C_smean_Js hU hUs p (hΨ i hi) (hΦ i hi) (hΨp i hi) (hΦp i hi) hx)

/-- On an open `s` invariant set, the `s` mean of `∑ brA Ψ_i Φ_i` is the slow divergence of the
summed means of `Φ_i (-∂_(a_1) Ψ_i)` and `Φ_i ∂_(a_0) Ψ_i`. -/
theorem lem_5_6_C_smean_sum_brA {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {ι : Type}
    (s : Finset ι) {Ψ Φ : ι → P3 → ℝ} (hΨ : ∀ i ∈ s, ContDiffOn ℝ ∞ (Ψ i) U)
    (hΦ : ∀ i ∈ s, ContDiffOn ℝ ∞ (Φ i) U) {x : P3} (hx : x ∈ U) :
    smean (fun y ↦ ∑ i ∈ s, brA (Ψ i) (Φ i) y) x
      = dd (Ltr.a 0).vec
          (fun y ↦ ∑ i ∈ s, smean (fun z ↦ Φ i z * -dd (Ltr.a 1).vec (Ψ i) z) y) x
        + dd (Ltr.a 1).vec
          (fun y ↦ ∑ i ∈ s, smean (fun z ↦ Φ i z * dd (Ltr.a 0).vec (Ψ i) z) y) x := by
  have hF0 : ∀ i ∈ s, ContDiffOn ℝ ∞ (smean (fun z ↦ Φ i z * -dd (Ltr.a 1).vec (Ψ i) z)) U :=
    fun i hi ↦ contDiffOn_smean hU hUs ((hΦ i hi).mul (contDiffOn_dd hU (hΨ i hi) _).neg)
  have hF1 : ∀ i ∈ s, ContDiffOn ℝ ∞ (smean (fun z ↦ Φ i z * dd (Ltr.a 0).vec (Ψ i) z)) U :=
    fun i hi ↦ contDiffOn_smean hU hUs ((hΦ i hi).mul (contDiffOn_dd hU (hΨ i hi) _))
  have hB : ∀ i ∈ s, ContDiffOn ℝ ∞ (brA (Ψ i) (Φ i)) U := fun i hi ↦
    ((contDiffOn_dd hU (hΨ i hi) _).mul (contDiffOn_dd hU (hΦ i hi) _)).neg.add
      ((contDiffOn_dd hU (hΨ i hi) _).mul (contDiffOn_dd hU (hΦ i hi) _))
  rw [lem_5_6_C_dd_sum s (fun i hi ↦ differentiableAt_of_contDiffOn hU (hF0 i hi) hx),
    lem_5_6_C_dd_sum s (fun i hi ↦ differentiableAt_of_contDiffOn hU (hF1 i hi) hx),
    lem_5_6_C_smean_sum s (fun i hi ↦ sliceCont_of_contDiffOn hUs (hB i hi) hx),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi ↦ lem_5_6_C_smean_brA hU hUs (hΨ i hi) (hΦ i hi) hx)

end AffineCore.Construction.Cascade.SourceMeans
