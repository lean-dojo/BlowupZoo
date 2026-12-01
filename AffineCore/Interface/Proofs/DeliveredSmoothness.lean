/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Gauge.Statement.TimeRegularity.Main
import AffineCore.Framework.ODE.ZeroExtend
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Cascade.Framework.DerivedAllOrders
import AffineCore.Interface.Proofs.DeliveredDerivControl

/-!
# Proposition 6.1, part H8: smooth skeleton and smooth ramp

Part H8 of Proposition 6.1: the skeleton quantities of each stage are smooth and bounded at every
order, and the ramp `ρ_m(t) = η(Γ_m (t - t_in(m)))` switches on smoothly, vanishing to all orders at
`t_in(m)` (`DeliveredSmoothnessStatement.proof`). The bounds come from part A3 of Theorem A.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open Planar Cascade StageAnalysis TwoScale TimeRegularity Ladders

namespace Interface

namespace DeliveredSmoothnessStatement

/-- The ramp of stage `m ≥ 1` is `t ↦ η(Γ_m (t - t_in(m)))`. -/
private theorem h8_ramp_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (hm : 1 ≤ m) :
    S.ramp P N1 k m = fun t ↦ P.eta (S.Gam P N1 k m * (t - S.tIn m)) := by
  funext t
  unfold SkeletonReadout.ramp
  rw [ite_eq_right (by omega)]

/-- For an admissible design and `Γ_m > 0`, the ramp is smooth, zero up to `t_in(m)`, one from
`t_in(m) + 1/Γ_m` on, and all its derivatives vanish at `t_in(m)`. -/
private theorem h8_ramp_facts (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (hm : 1 ≤ m) (hP : P.Admissible) (hΓ : 0 < S.Gam P N1 k m) :
    ContDiff ℝ ∞ (S.ramp P N1 k m) ∧ (∀ t : ℝ, t ≤ S.tIn m → S.ramp P N1 k m t = 0) ∧
    (∀ t : ℝ, S.tIn m + (S.Gam P N1 k m)⁻¹ ≤ t → S.ramp P N1 k m t = 1) ∧
    (∀ n : ℕ, 1 ≤ n → iteratedDeriv n (S.ramp P N1 k m) (S.tIn m) = 0) := by
  rw [h8_ramp_eq P N1 k S m hm]
  have hsm : ContDiff ℝ ∞ (fun t ↦ P.eta (S.Gam P N1 k m * (t - S.tIn m))) :=
    hP.eta_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hzero : ∀ t : ℝ, t ≤ S.tIn m → P.eta (S.Gam P N1 k m * (t - S.tIn m)) = 0 := by
    intro t ht
    exact hP.eta_zero _ (mul_nonpos_of_nonneg_of_nonpos hΓ.le (by linarith))
  refine ⟨hsm, hzero, fun t ht ↦ hP.eta_one _ ?_, fun n _ ↦
    ODE.iteratedDeriv_eq_zero_of_flat _ (S.tIn m) hsm (fun t ht ↦ hzero t ht) n
      (S.tIn m) self_mem_Iic⟩
  have h1 : (S.Gam P N1 k m)⁻¹ ≤ t - S.tIn m := by linarith
  calc (1 : ℝ) = S.Gam P N1 k m * (S.Gam P N1 k m)⁻¹ := (mul_inv_cancel₀ hΓ.ne').symm
    _ ≤ S.Gam P N1 k m * (t - S.tIn m) := mul_le_mul_of_nonneg_left h1 hΓ.le

/-- A smooth weight vanishing up to `t_in(m)` times a function smooth on the window is smooth on
`(0, T*)`. -/
private theorem h8_smooth_ramped (S : SkeletonReadout) (m : ℕ) (w g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ∞ g (S.Iwin m)) (hw : ContDiff ℝ ∞ w)
    (hflat : ∀ t : ℝ, t ≤ S.tIn m → w t = 0) :
    ContDiffOn ℝ ∞ (fun t ↦ w t * g t) (Ioo 0 S.Tstar) := by
  intro t ht
  have hT : t < (t + S.Tstar) / 2 := by linarith [ht.2]
  have hT' : (t + S.Tstar) / 2 < S.Tstar := by linarith [ht.2]
  have hgc : ContDiffOn ℝ ∞ g (Icc (S.tIn m) ((t + S.Tstar) / 2)) :=
    hg.mono (Icc_subset_Ico_right hT')
  have h := ODE.contDiffOn_smul_of_flat (S.tIn m) ((t + S.Tstar) / 2) g w hgc hw
    (fun s hs ↦ hflat s hs)
  have h' : ContDiffOn ℝ ∞ (fun t ↦ w t * g t) (Iic ((t + S.Tstar) / 2)) :=
    h.congr (fun s _ ↦ by rw [smul_eq_mul])
  exact (h'.contDiffAt (Iic_mem_nhds hT)).contDiffWithinAt

/-- H8 at one stage, from part A3 of Theorem A and the facts of Lemma S. -/
private theorem h8_core (W : StageWindows) (Lc : CascadeLetters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m)
    (hV : W.Valid) (hP : P.Admissible) (hS : ReadoutFacts W P ε N1 k S)
    (hA3 : AllOrdersControl P N1 k S C m) :
    CascadeHypH8 W Lc P B ε N1 k S m := by
  obtain ⟨-, -, hD, hM, hMi, hz, hG, hah, hbh, hΘ, hΩ, hB, hw⟩ := hA3
  have hΓ : 0 < S.Gam P N1 k m := hS.Gam_pos hm
  obtain ⟨hwsm, hw0, hw1, hwflat⟩ := h8_ramp_facts P N1 k S m hm hP hΓ
  obtain ⟨hDsm, hGsm⟩ := hS.background_smooth hm
  have hΘsm := hS.Theta_smooth hm
  have hΩsm := hS.Omega_smooth hm
  have hEq : EqOn (aHat P N1 k S m) (S.ahat P N1 k m) (S.Iwin m) := by
    intro t ht
    exact Interface.DeliveredDerivControlStatement.h2_aHat_eq P N1 k S m t
        (hS.zeta_polar hm ht).1
      (lt_of_lt_of_le hV.zetaLo_pos (hS.zeta_window hm ht).1).ne'
  have hah' : SmoothBoundedOn S m (aHat P N1 k S m) := by
    refine ⟨hah.1.congr hEq, fun n ↦ ?_⟩
    obtain ⟨bnd, hbnd⟩ := hah.2 n
    exact ⟨bnd, fun t ht ↦ by rw [iteratedDerivWithin_congr hEq ht]; exact hbnd t ht⟩
  have hΩhat : ContDiffOn ℝ ∞ (S.OmegaHat P N1 m) (S.Iwin m) := by
    have h := (hΩsm.const_smul (S.sigma (m - 1))).div_const (N P N1 m)
    exact h.congr (fun t _ ↦ by simp only [SkeletonReadout.OmegaHat, smul_eq_mul])
  refine ⟨hD, hM, hMi, hz, hG, hah', hbh, hΘ, hΩ, hB, hw,
    dao_sb_derived_of_facts hm hV hS hM hMi hz hG hΘ hΩ, ⟨hDsm, hGsm⟩, hwsm, hw0, hw1, hwflat,
    h8_smooth_ramped S m _ _ hΘsm hwsm hw0, h8_smooth_ramped S m _ _ hΩhat hwsm hw0, ?_⟩
  intro t ht
  rw [hw0 t ht.2, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

end DeliveredSmoothnessStatement

open Interface.DeliveredSmoothnessStatement in
/-- Proposition 6.1 (H8). Every readout in standing with Theorem A, under `Largeness`, satisfies
`CascadeHypH8` at every stage `m ≥ 1`. -/
theorem DeliveredSmoothnessStatement.proof : DeliveredSmoothnessStatement := by
  intro W Lc A C P B ε _ K N1 k S hA _ m hm
  obtain ⟨-, -, hA3, -⟩ := hA.budgets m hm
  exact h8_core W Lc C P B ε N1 k S m hm hA.skel.valid hA.skel.admissible hA.skel.facts hA3

end Interface

end AffineCore
