/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes

public import AffineCore.Cascade.Framework.Exit
public import BoussinesqBlowup.Kit.MixedBounds

/-!
# Smoothness of a layer in physical variables

A cascade function `Φ` smooth on the slab gives, through `natural N ζ M⁻¹ Φ`, a function of `(t, x)`
that is smooth on the time domain (`natural_contDiffOn_cdom`) and, when `Φ` vanishes up to `t_in`,
on all times before `T_*` (`natural_contDiffOn_Iio`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses PDE

/-- `(t, x) ↦ Φ(t, N ⟨ζ(t), x⟩, M⁻¹(t) x)` is smooth on `(t0, T_*) × R2` when `ζ`, `M⁻¹` and `Φ`
are. -/
private theorem natural_contDiffOn_cdom {D : Frame} {N : ℝ} {zeta' : ℝ → R2}
    {Minv' : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta' D.cdom) (hM : ContDiffOn ℝ ∞ Minv' D.cdom) {Φ : P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) :
    ContDiffOn ℝ ∞ (natural N zeta' Minv' Φ) (D.cdom ×ˢ (univ : Set R2)) := by
  unfold natural
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ z.1) (D.cdom ×ˢ (univ : Set R2)) :=
    contDiff_fst.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ N * inner ℝ (zeta' z.1) z.2)
      (D.cdom ×ˢ (univ : Set R2)) :=
    contDiffOn_const.mul ((hz.comp contDiff_fst.contDiffOn (fun _ ↦ And.left)).inner ℝ
      contDiff_snd.contDiffOn)
  have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Minv' z.1 z.2) (D.cdom ×ˢ (univ : Set R2)) :=
    (hM.comp contDiff_fst.contDiffOn (fun _ ↦ And.left)).clm_apply contDiff_snd.contDiffOn
  exact hΦ.comp (h1.prodMk (h2.prodMk h3)) (fun z hz ↦ hz.1)

/-- If moreover `Φ` vanishes up to `t_in`, the composite is smooth on `(-∞, T_*) × R2`. -/
theorem natural_contDiffOn_Iio {D : Frame} {N : ℝ} {zeta' : ℝ → R2} {Minv' : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta' D.cdom) (hM : ContDiffOn ℝ ∞ Minv' D.cdom) {Φ : P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) (hvan : ∀ x : P3, x.1 ≤ D.tin → Φ x = 0) :
    ContDiffOn ℝ ∞ (natural N zeta' Minv' Φ) (Iio D.Tstar ×ˢ (univ : Set R2)) := by
  intro z hzm
  by_cases h0 : D.t0 < z.1
  · have hmem : z ∈ D.cdom ×ˢ (univ : Set R2) := ⟨⟨h0, hzm.1⟩, mem_univ _⟩
    have hopen : IsOpen (D.cdom ×ˢ (univ : Set R2)) := D.isOpen_cdom.prod isOpen_univ
    exact ((natural_contDiffOn_cdom hz hM hΦ z hmem).contDiffAt
        (hopen.mem_nhds hmem)).contDiffWithinAt
  · have hopen : IsOpen (Iio D.tin ×ˢ (univ : Set R2)) := isOpen_Iio.prod isOpen_univ
    have hmem : z ∈ Iio D.tin ×ˢ (univ : Set R2) :=
      ⟨lt_of_le_of_lt (not_lt.1 h0) D.t0_lt_tin, mem_univ _⟩
    have hev : natural N zeta' Minv' Φ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) (fun y hy ↦ hvan _ (le_of_lt hy.1))
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Every iterated partial derivative of the zero function is zero. -/
theorem Cm24_iterPartial_zero : ∀ w : List (Fin 2),
    iteratedPartialDeriv w (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0
  | [] => rfl
  | i :: w => by
    rw [iteratedPartialDeriv_cons, Cm24_iterPartial_zero w]
    funext x
    simp [PDE.partialDeriv]

end AffineCore.Framework.Cascade
