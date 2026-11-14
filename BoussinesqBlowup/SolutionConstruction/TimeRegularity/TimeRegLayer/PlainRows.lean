/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Hypotheses
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.LayerRows
import BoussinesqBlowup.Lit.PotentialTheory

/-!
# Plain time bounds of the layer fields and the stirrer

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `timeReg_plain_of_struct_aux_below`: Before the switch-on time a switched field has zero time
  derivatives.
* `timeReg_plain_of_struct_aux_at`: At the switch-on time a smooth field that vanishes before it has
  zero time derivatives.
* `timeReg_plain_of_struct_aux_interior`: At positive times the derivatives within `[0, ∞)` are the
  ordinary derivatives.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- Before the switch-on time a switched field has zero time derivatives. -/
theorem timeReg_plain_of_struct_aux_below (G : ℝ → R2 → ℝ) (a t : ℝ) (hta : t < a)
    (j : ℕ) (y : R2) :
    iteratedDerivWithin j (fun τ ↦ if a ≤ τ then G τ y else 0) (Ici 0) t = 0 := by
  have hev : (fun τ ↦ if a ≤ τ then G τ y else 0) =ᶠ[𝓝[Ici 0] t] fun _ ↦ (0 : ℝ) := by
    apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [Iio_mem_nhds hta] with τ hτ
    exact ite_eq_right (not_le.2 hτ)
  have h0 : (fun τ ↦ if a ≤ τ then G τ y else 0) t = (fun _ ↦ (0 : ℝ)) t :=
    ite_eq_right (not_le.2 hta)
  unfold iteratedDerivWithin
  rw [hev.iteratedFDerivWithin_eq h0 j, iteratedFDerivWithin_fun_zero]
  rfl

/-- At the switch-on time a smooth field that vanishes before it has zero time derivatives. -/
theorem timeReg_plain_of_struct_aux_at (f : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Iic b)) (hzero : ∀ τ < a, f τ = 0) (j : ℕ) :
    iteratedDerivWithin j f (Ici 0) a = 0 := by
  have hca : ContDiffAt ℝ ∞ f a := hf.contDiffAt (Iic_mem_nhds hab)
  have hcaj : ContDiffAt ℝ (j : ℕ∞) f a := hca.of_le (by exact_mod_cast le_top)
  have h1 : iteratedDerivWithin j f (Ici 0) a = iteratedDeriv j f a := by
    unfold iteratedDerivWithin iteratedDeriv
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 0) hcaj (mem_Ici.2 ha)]
  have h2 : iteratedDerivWithin j f (Iic a) a = iteratedDeriv j f a := by
    unfold iteratedDerivWithin iteratedDeriv
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic a) hcaj (mem_Iic.2 le_rfl)]
  have hfa : f a = 0 := by
    have hcont : ContinuousAt f a := hca.continuousAt
    have t1 : Tendsto f (𝓝[<] a) (𝓝 (f a)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto f (𝓝[<] a) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (hzero τ hτ).symm
    exact tendsto_nhds_unique t1 t2
  have h3 : iteratedDerivWithin j f (Iic a) a = 0 := by
    have heq : EqOn f (fun _ ↦ (0 : ℝ)) (Iic a) := by
      intro τ hτ
      rcases eq_or_lt_of_le (mem_Iic.1 hτ) with h | h
      · rw [h]; exact hfa
      · exact hzero τ h
    rw [iteratedDerivWithin_congr heq (mem_Iic.2 le_rfl)]
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_fun_zero]; rfl
  rw [h1, ← h2, h3]

/-- At positive times the derivatives within `[0, ∞)` are the ordinary derivatives. -/
theorem timeReg_plain_of_struct_aux_interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (t : ℝ) (ht : 0 < t) (j : ℕ) : iteratedDerivWithin j f (Ici 0) t =
      iteratedDeriv j f t := by
  rw [← iteratedDerivWithin_univ]
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  filter_upwards [Ioi_mem_nhds ht] with s hs
  apply propext
  show s ∈ Ici 0 ↔ s ∈ univ
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_Ici.2 (le_of_lt hs)⟩

end SolutionConstruction
end BoussinesqBlowup
