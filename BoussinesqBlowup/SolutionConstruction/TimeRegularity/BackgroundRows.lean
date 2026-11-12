/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.MixedBounds
import Mathlib.Analysis.Complex.ExponentialBounds

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.BackgroundRows.Decomposition

/-!
# The background time data of the layers

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `contDiffOn_pdt`: The time derivative of a jointly smooth field is jointly smooth.
* `contDiffOn_pd`: A spatial partial of a jointly smooth field is jointly smooth.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg PDE

/-- The time derivative of a jointly smooth field is jointly smooth. -/
theorem contDiffOn_pdt (F : ℝ → R2 → ℝ) (T₂ τ : ℝ) (hτ : τ < T₂)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt F z.1 z.2) (Icc 0 τ ×ˢ univ) := by
  obtain hT₂ | hT₂ := le_or_gt T₂ 0
  · rw [Icc_eq_empty_of_lt (hτ.trans_le hT₂), empty_prod]
    exact contDiffOn_empty
  have h1 := Kit.contDiffOn_iteratedDerivWithin_slice_fst 0 T₂ hT₂ (fun z ↦ F z.1 z.2) hF 1
  have hsub : Icc 0 τ ×ˢ (univ : Set R2) ⊆ Icc 0 T₂ ×ˢ univ :=
    prod_mono (Icc_subset_Icc le_rfl hτ.le) subset_rfl
  refine (h1.mono hsub).congr (fun z hz ↦ ?_)
  change derivWithin (fun s ↦ F s z.2) (Ici 0) z.1 =
      iteratedDerivWithin 1 (fun s ↦ F s z.2) (Icc 0 T₂) z.1
  rw [iteratedDerivWithin_one]
  apply derivWithin_congr_set
  filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hz.1.2 hτ)] with s hs
  apply propext
  show s ∈ Ici 0 ↔ s ∈ Icc 0 T₂
  exact ⟨fun h ↦ ⟨h, le_of_lt hs⟩, fun h ↦ h.1⟩

/-- A spatial partial of a jointly smooth field is jointly smooth. -/
theorem contDiffOn_pd (F : ℝ → R2 → ℝ) (T₂ : ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (F z.1) z.2) (Icc 0 T₂ ×ˢ univ) :=
  (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp_contDiffOn
    (Kit.fderiv_slice_contDiffOn F 0 T₂ hF).2

end SolutionConstruction
end BoussinesqBlowup
