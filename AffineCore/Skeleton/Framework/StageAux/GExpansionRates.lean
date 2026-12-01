/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.PlantFacts

public import AffineCore.Skeleton.Framework.StageAux.GExpansion
import AffineCore.Skeleton.Framework.StageAux.Stage2Letters
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Signs, slope tracking and the growth rate along a growth run

Along a growth run the new layer starts on its growing mode (`gr_datum`), keeps `Θ < 0`, `Ω < 0` and
a positive slope (`gr_signs_along`), and its slope tracks the growing-mode slope `u*` within `1 ± μ`
(`gr_tracking_along`). Then the rate `a · slope` of `log Pamp` lies within `1 ± Kg εs` of `Γ`
(`gr_au_along`), the input of the hit-time claim.
-/

public section

noncomputable section

open Real Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansionRates

open Protocol Leaves RecoverGTop RecoverGOldRates RecoverGParent

/-- If `x ∈ [(1 - a) X, (1 + a) X]` and `y ∈ [1 - b, 1 + b]` with `a b ≤ c`, then `x y` lies in
`[(1 - (a + b)) X, (1 + (a + b + c)) X]`. -/
private theorem gr_mul_window {x y X a b c : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hab : a * b ≤ c) (hb1 : b ≤ 1) (hxlo : (1 - a) * X ≤ x) (hxhi : x ≤ (1 + a) * X)
    (hylo : 1 - b ≤ y) (hyhi : y ≤ 1 + b) :
    (1 - (a + b)) * X ≤ x * y ∧ x * y ≤ (1 + (a + b + c)) * X := by
  have hb : 0 ≤ b := by linarith
  have hy0 : 0 ≤ y := by linarith
  constructor
  · have hx0 : 0 ≤ x := le_trans (mul_nonneg (by linarith) hX) hxlo
    calc (1 - (a + b)) * X ≤ (1 - a) * X * (1 - b) := by nlinarith [mul_nonneg ha hb, hX]
      _ ≤ x * (1 - b) := mul_le_mul_of_nonneg_right hxlo (by linarith)
      _ ≤ x * y := mul_le_mul_of_nonneg_left hylo hx0
  · have h1 : x * y ≤ (1 + a) * X * y := mul_le_mul_of_nonneg_right hxhi hy0
    have h2 : (1 + a) * X * y ≤ (1 + a) * X * (1 + b) :=
      mul_le_mul_of_nonneg_left hyhi (by positivity)
    nlinarith [mul_nonneg hX (sub_nonneg.2 hab)]

/-- At planting the new layer has `Θ < 0` and slope equal to the growing-mode slope `u*`. -/
private theorem gr_datum (d : LeafData) (hst : GenStanding d) {x : ℝ → StageState (d.j + 1)}
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0) :
    (x (Readout.stageSetup d.pd d.j).tin).Theta (Fin.last d.j) < 0 ∧
      Readings.slope (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) =
        Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).tin
          (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) := by
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hseed : (Readout.stageSetup d.pd d.j).inp.seed < 0 := hst.growthFacts.seed_neg
  rw [hx0]
  revert hseed
  rw [hn]
  intro hseed
  rw [Protocol.stageSetup_succ_x0]
  exact ⟨by rw [Protocol.Theta_plantState_last]; exact hseed,
    Protocol.slope_plantState_last _ _ _ _ _ hseed.ne⟩

/-- Along a growth run of leaf data in standing, the new layer has `Θ < 0`, `Ω < 0` and positive
slope. -/
theorem gr_signs_along (d : LeafData) (hst : GenStanding d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hA : GExpansion.Along d c x)
    (hc : (Readout.stageSetup d.pd d.j).tin ≤ c) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (x t).Theta (Fin.last d.j) < 0 ∧ (x t).Omega (Fin.last d.j) < 0 ∧
        0 < Readings.slope (x t) (Fin.last d.j) := by
  obtain ⟨hx, hx0, hass, hF⟩ := hA
  have hv : GrowthValues d := growthValues_ofLetters d hst.hcGeq
  have hW := growthWindows_of_facts d hst hv ⟨hx, hx0, hass⟩ hF
  have haLo := aLoG_pos d hst hst.hCdef
  obtain ⟨hΘ0, hu0⟩ := gr_datum d hst hx0
  have hus0 : 0 < Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
      (Readout.stageSetup d.pd d.j).tin (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) := by
    unfold Readings.ustar
    exact Real.sqrt_pos.2 (div_pos (hW.bcoef_pos _ ⟨le_rfl, hc⟩)
      (haLo.trans_le (hW.acoef_lo _ ⟨le_rfl, hc⟩)))
  have hΩ0 : (x (Readout.stageSetup d.pd d.j).tin).Omega (Fin.last d.j) < 0 := by
    have h : (x (Readout.stageSetup d.pd d.j).tin).Omega (Fin.last d.j) =
        Readings.slope (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) *
          (x (Readout.stageSetup d.pd d.j).tin).Theta (Fin.last d.j) := by
      unfold Readings.slope; field_simp [hΘ0.ne]
    rw [h, hu0]; exact mul_neg_of_pos_of_neg hus0 hΘ0
  have h := ODE.quadrant_invariant_neg
    (Θ := fun t ↦ (x t).Theta (Fin.last d.j)) (Ω := fun t ↦ (x t).Omega (Fin.last d.j))
    (ac := fun t ↦
      Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j))
    (bc := fun t ↦ Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j))
    ((StageState.continuous_Theta _).comp_continuousOn hx.cont)
    ((StageState.continuous_Omega _).comp_continuousOn hx.cont)
    (fun t ht ↦ Along.hasDerivAt_Theta hx ht (Fin.last d.j))
    (fun t ht ↦ Along.hasDerivAt_Omega hx ht (Fin.last d.j))
    (fun t ht ↦ haLo.trans_le (hW.acoef_lo t (Ioo_subset_Icc_self ht)))
    (fun t ht ↦ (hW.bcoef_pos t (Ioo_subset_Icc_self ht)).le) hΘ0 hΩ0
  intro t ht
  obtain ⟨hΘ, hΩ⟩ := h t ht
  exact ⟨hΘ, hΩ, by unfold Readings.slope; exact div_pos_of_neg_of_neg hΩ hΘ⟩

/-- Along a growth run, the slope of the new layer stays within `1 ± μ` of `u*` when `μ sqrt (a b)`
dominates the rates of `a` and `b`. -/
theorem gr_tracking_along (d : LeafData) (hst : GenStanding d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hA : GExpansion.Along d c x)
    (hc : (Readout.stageSetup d.pd d.j).tin ≤ c) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hμ : (raG d (alphaCapG d) + rbG d) / 2 ≤ μ * Real.sqrt (aLoG d * bLoG d)) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      GExpansion.TrackingClaim μ (Readings.slope (x t) (Fin.last d.j))
        (Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)) := by
  have hsg := gr_signs_along d hst hA hc
  obtain ⟨hx, hx0, hass, hF⟩ := hA
  have hv : GrowthValues d := growthValues_ofLetters d hst.hcGeq
  have hcb : ChartBudget d :=
    chartBudget_ofLetters d hst hv.vthOldLoA hv.vthOldHiA hv.phiPrevA hst.hCdef
  have hR := oldLayerRates_of d hst hcb ⟨hx, hx0, hass⟩
  have hW := growthWindows_of_facts d hst hv ⟨hx, hx0, hass⟩ hF
  have haLo := aLoG_pos d hst hst.hCdef
  have hΘ : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, (x t).Theta (Fin.last d.j) ≠ 0 :=
    fun t ht ↦ (hsg t ht).1.ne
  have hac : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) :=
    fun t ht ↦ haLo.trans_le (hW.acoef_lo t (Ioo_subset_Icc_self ht))
  have hpos : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) := by
    intro t ht
    unfold Readings.ustar
    exact Real.sqrt_pos.2 (div_pos (hW.bcoef_pos t ht) (haLo.trans_le (hW.acoef_lo t ht)))
  have huc : ContinuousOn (fun t ↦ Readings.slope (x t) (Fin.last d.j))
      (Icc (Readout.stageSetup d.pd d.j).tin c) := by
    unfold Readings.slope
    exact ((StageState.continuous_Omega _).comp_continuousOn hx.cont).div
      ((StageState.continuous_Theta _).comp_continuousOn hx.cont) hΘ
  have hu : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      HasDerivAt (fun s ↦ Readings.slope (x s) (Fin.last d.j))
        (Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) -
          Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
            Readings.slope (x t) (Fin.last d.j) ^ 2) t :=
    fun t ht ↦ Along.hasDerivAt_slope hx ht (Fin.last d.j) (hΘ t (Ioo_subset_Icc_self ht))
  have hrel : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
          Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ^ 2 =
        Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := by
    intro t ht
    unfold Readings.ustar
    rw [Real.sq_sqrt (div_nonneg (hW.bcoef_pos t (Ioo_subset_Icc_self ht)).le (hac t ht).le)]
    field_simp [(hac t ht).ne']
  have hus := ustar_deriv_of_facts d hst hv ⟨hx, hx0, hass⟩ hF
  have hell := fun t ht ↦ ell_le_mu_of_facts d hst hv ⟨hx, hx0, hass⟩ hF hμ0.le hμ ht (hR t ht)
  have h0 : Readings.slope (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) /
      Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).tin
        (x (Readout.stageSetup d.pd d.j).tin) (Fin.last d.j) ∈ Icc (1 - μ) (1 + μ) := by
    rw [(gr_datum d hst hx0).2, div_self (hpos _ ⟨le_rfl, hc⟩).ne']
    exact ⟨by linarith, by linarith⟩
  intro t ht
  have h := ODE.riccati_tracking hμ0 hμ1 huc hW.ustar_cont hu hus hpos hac hrel hell h0 t ht
  have hp := hpos t ht
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at h
  exact h

/-- Along a growth run, the rate `a · slope` of `log Pamp` lies within `1 ± Kg εs` of `Γ`. -/
theorem gr_au_along (d : LeafData) (hst : GenStanding d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hA : GExpansion.Along d c x)
    (hc : (Readout.stageSetup d.pd d.j).tin ≤ c)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hμ : (raG d (alphaCapG d) + rbG d) / 2 ≤ μ * Real.sqrt (aLoG d * bLoG d))
    {Kgam ν Kg : ℝ} (hγ : GExpansion.GammaWindowAlong d c x Kgam)
    (hKgam : 0 ≤ Kgam) (hν : μ ≤ ν * d.epsS) (hg1 : Kgam * d.epsS ≤ 1) (hν1 : ν * d.epsS ≤ 1)
    {C : ℝ} (hC : Kgam * d.epsS * (ν * d.epsS) ≤ C * d.epsS) (hKg : Kgam + ν + C ≤ Kg) :
    ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      (1 - Kg * d.epsS) * GamTopG d ≤
          Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
            Readings.slope (x t) (Fin.last d.j) ∧
        Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
            Readings.slope (x t) (Fin.last d.j) ≤ (1 + Kg * d.epsS) * GamTopG d := by
  have htrack := gr_tracking_along d hst hA hc hμ0 hμ1 hμ
  obtain ⟨hx, hx0, hass, hF⟩ := hA
  have hv : GrowthValues d := growthValues_ofLetters d hst.hcGeq
  have hW := growthWindows_of_facts d hst hv ⟨hx, hx0, hass⟩ hF
  have haLo := aLoG_pos d hst hst.hCdef
  have hεs := hst.hεs
  have hΓ0 : 0 ≤ GamTopG d := by
    rw [GamTopG_eq]
    have hσ : 0 < sigJ d := by
      have := hst.hH.sigma_pos d.j (by have := hst.one_le; omega)
      dsimp only [LeafData.S] at this; exact this
    obtain ⟨hs0, hs1, hε4⟩ := sAngG_window d hst
    exact mul_nonneg hσ.le (Real.sin_nonneg_of_nonneg_of_le_pi hs0.le
      (by linarith [Real.pi_gt_three]))
  intro t ht
  have htI := Ioo_subset_Icc_self ht
  set a := Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)
    with hadef
  set b := Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) with hbdef
  set u := Readings.slope (x t) (Fin.last d.j)
  set us := Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)
    with husdef
  have ha : 0 < a := haLo.trans_le (hW.acoef_lo t htI)
  have hb : 0 < b := hW.bcoef_pos t htI
  have hus : 0 < us := by
    rw [husdef]; unfold Readings.ustar; exact Real.sqrt_pos.2 (div_pos hb ha)
  obtain ⟨hrl, hru⟩ := htrack t htI
  have hγ' := hγ t htI
  rw [← GamTopG_eq] at hγ'
  have haus : a * us = Real.sqrt (a * b) := by
    rw [husdef]; unfold Readings.ustar; rw [← hadef, ← hbdef];
        exact Stage2Letters.mul_sqrt_div_eq ha
  have hr : 1 - ν * d.epsS ≤ u / us ∧ u / us ≤ 1 + ν * d.epsS := by
    rw [le_div_iff₀ hus, div_le_iff₀ hus]
    constructor <;> nlinarith [hrl, hru, hus, hν]
  have hprod := gr_mul_window (x := a * us) (y := u / us) (X := GamTopG d)
    (a := Kgam * d.epsS) (b := ν * d.epsS) (c := C * d.epsS) hΓ0 (by positivity) hg1
    hC hν1
    (by rw [haus]; exact hγ'.1) (by rw [haus]; exact hγ'.2) hr.1 hr.2
  have heq : a * us * (u / us) = a * u := by field_simp
  rw [heq] at hprod
  have hν0 : 0 ≤ ν * d.epsS := le_trans hμ0.le hν
  have hC0 : 0 ≤ C * d.epsS := le_trans (mul_nonneg (mul_nonneg hKgam hεs.le) hν0) hC
  have hlo : (1 - Kg * d.epsS) * GamTopG d ≤ (1 - (Kgam * d.epsS + ν * d.epsS)) * GamTopG d := by
    apply mul_le_mul_of_nonneg_right _ hΓ0; nlinarith [hKg, hεs, hC0]
  have hhi : (1 + (Kgam * d.epsS + ν * d.epsS + C * d.epsS)) * GamTopG d ≤
      (1 + Kg * d.epsS) * GamTopG d := by
    apply mul_le_mul_of_nonneg_right _ hΓ0; nlinarith [hKg, hεs]
  exact ⟨hlo.trans hprod.1, hprod.2.trans hhi⟩

end GExpansionRates
end StageAux
end Skeleton
end AffineCore
