/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore.Repack
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates.ScheduleSizes
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.PlainRows

/-!
# Time regularity of the layers

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `timeReg_succ_control_aux_rlim`: A bound on `(t, b')` passes to `t` by right continuity.
* `timeReg_succ_control_aux_ioo`: Iterated derivatives within an interval agree with ordinary ones
  at interior points.
* `timeReg_succ_control_aux_window`: Under the window law `ψ' = -S`, `ψ^(n + 1) = -S^(n)`.
* `timeReg_succ_control_aux_man`: On the manoeuvre `ψ = ψref + q` with `ψref' = -S`, so `ψ^(n + 1) =
  -S^(n) + q^(n + 1)`.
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

/-- A bound on `(t, b')` passes to `t` by right continuity. -/
theorem timeReg_succ_control_aux_rlim (G : ℝ → ℝ) (a b t b' M : ℝ) (hG : ContinuousOn G (Icc a b))
    (ht : t ∈ Ico a b) (htb' : t < b')
    (hM : ∀ x ∈ Ioo t b', |G x| ≤ M) : |G t| ≤ M := by
  -- Work on `(t, min b' b)`, inside both `(t, b')` and `[a, b]`.
  have htb'' : t < min b' b := lt_min htb' ht.2
  have hc : ContinuousWithinAt G (Icc a b) t := hG t ⟨ht.1, ht.2.le⟩
  have hc' : ContinuousWithinAt G (Ioo t (min b' b)) t :=
    hc.mono fun x hx ↦ ⟨ht.1.trans hx.1.le, hx.2.le.trans (min_le_right _ _)⟩
  have hlim : Filter.Tendsto (fun x ↦ |G x|) (𝓝[Ioo t (min b' b)] t) (𝓝 |G t|) :=
    (continuous_abs.tendsto _).comp hc'.tendsto
  have : (𝓝[Ioo t (min b' b)] t).NeBot := left_nhdsWithin_Ioo_neBot htb''
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx ↦
    hM x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩)

/-- Iterated derivatives within an interval agree with ordinary ones at interior points. -/
theorem timeReg_succ_control_aux_ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (a b t : ℝ) (ht : t ∈ Ioo a b) (j : ℕ) :
    iteratedDerivWithin j f (Icc a b) t = iteratedDeriv j f t := by
  rw [← iteratedDerivWithin_univ]
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  apply propext
  show s ∈ Icc a b ↔ s ∈ univ
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨hs.1.le, hs.2.le⟩⟩

/-- A function whose derivative is smooth on an open interval is smooth there. -/
private theorem timeReg_succ_control_aux_prim (f g : ℝ → ℝ) (a c : ℝ)
    (hlaw : ∀ x ∈ Ioo a c, HasDerivAt f (g x) x) (hg : ContDiffOn ℝ ∞ g (Ioo a c)) :
    ContDiffOn ℝ ∞ f (Ioo a c) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).2
  refine ⟨fun x hx ↦ (hlaw x hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact hg.congr fun x hx ↦ (hlaw x hx).deriv

/-- Under the window law `ψ' = -S`, `ψ^(n + 1) = -S^(n)`. -/
theorem timeReg_succ_control_aux_window (ψ S : ℝ → ℝ) (a c t : ℝ) (ht : t ∈ Ioo a c)
    (hlaw : ∀ t' ∈ Icc a c, HasDerivWithinAt ψ (-(S t')) (Icc a c) t') (n : ℕ) :
    iteratedDeriv (n + 1) ψ t = -(iteratedDeriv n S t) := by
  rw [iteratedDeriv_succ']
  have hev : deriv ψ =ᶠ[𝓝 t] fun x ↦ -S x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact ((hlaw x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_neg]

/-- On the manoeuvre `ψ = ψref + q` with `ψref' = -S`, so `ψ^(n + 1) = -S^(n) + q^(n + 1)`. -/
theorem timeReg_succ_control_aux_man (ψ ψref q S : ℝ → ℝ) (a c t : ℝ) (ht : t ∈ Ioo a c)
    (hsplit : ∀ t' ∈ Icc a c, ψ t' = ψref t' + q t')
    (hlaw : ∀ t' ∈ Icc a c, HasDerivWithinAt ψref (-(S t')) (Icc a c) t')
    (hS : ContDiffOn ℝ ∞ S (Icc a c)) (hq : ContDiffOn ℝ ∞ q (Icc a c)) (n : ℕ) :
    iteratedDeriv (n + 1) ψ t = -(iteratedDeriv n S t) + iteratedDeriv (n + 1) q t := by
  have hI : Ioo a c ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hev : ψ =ᶠ[𝓝 t] fun x ↦ ψref x + q x := by
    filter_upwards [hI] with x hx; exact hsplit x ⟨hx.1.le, hx.2.le⟩
  rw [hev.iteratedDeriv_eq]
  have hrefd : ∀ x ∈ Ioo a c, HasDerivAt ψref (-(S x)) x := fun x hx ↦
    (hlaw x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hrefC : ContDiffAt ℝ ∞ ψref t :=
    (timeReg_succ_control_aux_prim ψref (fun x ↦ -S x) a c hrefd
      ((hS.mono Ioo_subset_Icc_self).neg)).contDiffAt hI
  have hqC : ContDiffAt ℝ ∞ q t := (hq.mono Ioo_subset_Icc_self).contDiffAt hI
  rw [iteratedDeriv_fun_add (hrefC.of_le (by exact_mod_cast le_top))
      (hqC.of_le (by exact_mod_cast le_top))]
  congr 1
  rw [iteratedDeriv_succ']
  have hev2 : deriv ψref =ᶠ[𝓝 t] fun x ↦ -S x := by
    filter_upwards [hI] with x hx; exact (hrefd x hx).deriv
  rw [hev2.iteratedDeriv_eq, iteratedDeriv_fun_neg]

end SolutionConstruction
end BoussinesqBlowup
