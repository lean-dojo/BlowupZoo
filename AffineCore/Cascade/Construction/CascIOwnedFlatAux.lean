/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Calculus

/-!
# Derivatives vanish on the boundary of a vanishing region

A `C¹` function that vanishes on an open region has zero value and zero derivative on its closure,
inside the domain of smoothness. For the region `|a| > ℓ` this gives flatness of the levels on the
boundary `|a| = ℓ` of the tube (`casc_i_own_f_fderiv_eq_zero_outer`), a step of the owned-force part
of the cascade lemma at the edge of the core.
-/

public section

noncomputable section
open Real Set Filter
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascIOwnedFlatAux

open AffineCore.CascadeClasses

/-- A function continuous on an open `U` and zero on `U ∩ W` is zero on `U ∩ closure W`. -/
private theorem casc_i_own_f_eq_zero_of_closure {E : Type*} [NormedAddCommGroup E] {U W : Set P3}
    {g : P3 → E} {z : P3} (hU : IsOpen U) (hg : ContinuousOn g U)
    (h0 : ∀ y ∈ U ∩ W, g y = 0) (hz : z ∈ U) (hzW : z ∈ closure W) : g z = 0 := by
  have hzc : z ∈ closure (U ∩ W) := by
    rw [mem_closure_iff_nhds] at hzW ⊢
    intro t ht
    obtain ⟨y, hy⟩ := hzW (t ∩ U) (inter_mem ht (hU.mem_nhds hz))
    exact ⟨y, hy.1.1, hy.1.2, hy.2⟩
  have hne : (𝓝[U ∩ W] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
  have h1 : Tendsto g (𝓝[U ∩ W] z) (𝓝 (g z)) :=
    (hg z hz).tendsto.mono_left (nhdsWithin_mono z inter_subset_left)
  have h2 : Tendsto g (𝓝[U ∩ W] z) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (fun y hy ↦ (h0 y hy).symm))
  exact tendsto_nhds_unique h1 h2

/-- A `C¹` function on an open `U` that is zero on `U ∩ W`, with `W` open, has zero derivative on
`U ∩ closure W`. -/
private theorem casc_i_own_f_fderiv_eq_zero_of_closure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U W : Set P3} {φ : P3 → F} {z : P3} (hU : IsOpen U) (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 1 φ U) (h0 : ∀ y ∈ U ∩ W, φ y = 0) (hz : z ∈ U) (hzW : z ∈ closure W) :
    fderiv ℝ φ z = 0 := by
  have hcont : ContinuousOn (fun y ↦ fderiv ℝ φ y) U := hφ.continuousOn_fderiv_of_isOpen hU le_rfl
  refine casc_i_own_f_eq_zero_of_closure hU hcont (fun y hy ↦ ?_) hz hzW
  have hev : φ =ᶠ[𝓝 y] (fun _ ↦ (0 : F)) :=
    Filter.eventuallyEq_of_mem ((hU.inter hW).mem_nhds hy) (fun y' hy' ↦ h0 y' hy')
  rw [hev.fderiv_eq]
  simp

/-- A point with `|a| = ℓ > 0` lies in the closure of the region `|a| > ℓ`. -/
private theorem casc_i_own_f_mem_closure_outer {ell : ℝ} (hell : 0 < ell) {q : P3}
    (hq : ‖q.2.2‖ = ell) :
    q ∈ closure {y : P3 | ell < ‖y.2.2‖} := by
  have hf : Continuous (fun c : ℝ ↦ ((q.1, q.2.1, c • q.2.2) : P3)) := by fun_prop
  have h1 : Tendsto (fun c : ℝ ↦ ((q.1, q.2.1, c • q.2.2) : P3)) (𝓝[Ioi 1] 1) (𝓝 q) := by
    have := (hf.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)) (a := 1))
    simpa using this
  refine mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall (fun c hc ↦ ?_))
  have hc1 : (1 : ℝ) < c := hc
  change ell < ‖c • q.2.2‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_pos.trans hc1), hq]
  nlinarith

/-- A smooth function that vanishes for `|a| > ℓ` has zero derivative at points with `|a| ≥ ℓ`. -/
theorem casc_i_own_f_fderiv_eq_zero_outer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set P3} {φ : P3 → F} (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) {ell : ℝ}
    (hell : 0 < ell) (h0 : ∀ y : P3, ell < ‖y.2.2‖ → φ y = 0) {z : P3} (hz : z ∈ U)
    (hzl : ell ≤ ‖z.2.2‖) : fderiv ℝ φ z = 0 := by
  have hW : IsOpen {y : P3 | ell < ‖y.2.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd))
  rcases hzl.lt_or_eq with hlt | heq
  · have hev : φ =ᶠ[𝓝 z] (fun _ ↦ (0 : F)) :=
      Filter.eventuallyEq_of_mem (hW.mem_nhds hlt) (fun y hy ↦ h0 y hy)
    rw [hev.fderiv_eq]
    simp
  · exact casc_i_own_f_fderiv_eq_zero_of_closure hU hW (hφ.of_le (by norm_cast))
      (fun y hy ↦ h0 y hy.2) hz (casc_i_own_f_mem_closure_outer hell heq.symm)

end AffineCore.Construction.Cascade.CascIOwnedFlatAux
