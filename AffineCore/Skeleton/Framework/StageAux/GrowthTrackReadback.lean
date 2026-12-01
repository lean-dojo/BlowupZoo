/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Stage2Letters

public import AffineCore.Skeleton.Framework.StageAux.GExpansionRates
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
import AffineCore.Skeleton.Framework.StageAux.GexpAlong
import AffineCore.Skeleton.Framework.StageAux.GExpansionWindow
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The tracking along a growth run

Along a growth run of stage `j` the slope of the newest layer stays within `kLogCoef εs` of the
growing-mode slope `ustar` (`tracking_kLogCoef_along`), and with the rate window this puts the
growth rate `a · slope` within `(2 Kγ + kLogCoef) εs` of `GamTopG` (`track_along`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthTrackReadback

open Protocol Leaves RecoverGTop GExpansion GExpansionRates

/-- In standing `kLogCoef εs ≤ 1/8`. -/
private theorem kLogCoef_epsS_le (d : LeafData) (hst : GenStanding d) :
    d.L.kLogCoef * d.epsS ≤ 1 / 8 := by
  have h1 := hst.hsmall.logCoef_eps
  have h2 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  linarith

/-- In standing, along a growth run up to `c ≥ tin`, the slope of the newest layer lies within the
factor `1 ± kLogCoef εs` of `ustar` on `[tin, c]`. -/
private theorem tracking_kLogCoef_along (d : LeafData) (hst : GenStanding d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hA : Along d c x)
    (hc : (Readout.stageSetup d.pd d.j).tin ≤ c) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      TrackingClaim (d.L.kLogCoef * d.epsS) (Readings.slope (x t) (Fin.last d.j))
        (Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)) := by
  intro t ht
  have hεs := hst.hεs
  have hkL := hst.hL.kLogCoef_pos
  have hL1 := one_le_LTopG d hst
  have hν := kLogCoef_epsS_le d hst
  set μ : ℝ := d.L.kLogCoef * d.epsS / LTopG d
  have hμ0 : 0 < μ := div_pos (mul_pos hkL hεs) (by linarith)
  have hμle : μ ≤ d.L.kLogCoef * d.epsS := div_le_self (mul_pos hkL hεs).le hL1
  have hμ1 : μ < 1 := by linarith
  have hcap := raG_rbG_le_of_standing d hst (growthValues_ofLetters d hst.hcGeq)
  obtain ⟨hlo, hhi⟩ := gr_tracking_along d hst hA hc hμ0 hμ1 hcap t ht
  have hus : 0 ≤ Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
      (Fin.last d.j) :=
    Real.sqrt_nonneg _
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hus) hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hus)

/-- In standing, along a growth run with the rate window `GammaWindowAlong` of size `Kγ`, at a time
with `a > 0`, the slope tracks `ustar` within `kLogCoef εs`, the rate `a · slope` lies within the
factor `1 ± (2 Kγ + kLogCoef) εs` of `GamTopG`, and it is positive. -/
theorem track_along (d : LeafData) (hst : GenStanding d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hA : Along d c x)
    (hc : (Readout.stageSetup d.pd d.j).tin ≤ c)
    {Kγ : ℝ} (hγ : GammaWindowAlong d c x Kγ) (hKγ0 : 0 ≤ Kγ)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c)
    (ha : 0 < Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)) :
    TrackingClaim (d.L.kLogCoef * d.epsS) (Readings.slope (x t) (Fin.last d.j))
        (Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)) ∧
    ((1 - (2 * Kγ + d.L.kLogCoef) * d.epsS) * GamTopG d ≤
        Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
          Readings.slope (x t) (Fin.last d.j) ∧
      Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
          Readings.slope (x t) (Fin.last d.j) ≤
        (1 + (2 * Kγ + d.L.kLogCoef) * d.epsS) * GamTopG d) ∧
    0 < Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
        Readings.slope (x t) (Fin.last d.j) := by
  have hεs := hst.hεs
  have hν := kLogCoef_epsS_le d hst
  have hkL := hst.hL.kLogCoef_pos
  have htr := tracking_kLogCoef_along d hst hA hc t ht
  obtain ⟨hlo, hhi⟩ := htr
  obtain ⟨-, -, hu⟩ := gr_signs_along d hst hA hc t ht
  obtain ⟨hγlo, hγhi⟩ := hγ t ht
  set a := Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)
  set b := Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) with hb_def
  set u := Readings.slope (x t) (Fin.last d.j) with hu_def
  set ν := d.L.kLogCoef * d.epsS with hν_def
  have hus : Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) =
      Real.sqrt (b / a) := rfl
  rw [hus] at hlo hhi
  have haus : a * Real.sqrt (b / a) = Real.sqrt (a * b) := Stage2Letters.mul_sqrt_div_eq ha
  have hΓ : GamTopG d = sigJ d * Real.sin (sAngG d) := GamTopG_eq d
  rw [← hΓ] at hγlo hγhi
  have hΓ0 : 0 ≤ GamTopG d := by
    rw [hΓ]
    exact (mul_pos (GExpansionWindow.sigJ_pos d hst) (GexpAlong.sin_sAngG_pos d hst)).le
  have hν0 : 0 ≤ ν := (mul_pos hkL hεs).le
  have hKε0 : 0 ≤ Kγ * d.epsS := mul_nonneg hKγ0 hεs.le
  have h1 : (1 - ν) * Real.sqrt (a * b) ≤ a * u := by
    have := mul_le_mul_of_nonneg_left hlo ha.le
    calc (1 - ν) * Real.sqrt (a * b) = a * ((1 - ν) * Real.sqrt (b / a)) := by rw [← haus]; ring
      _ ≤ a * u := this
  have h2 : a * u ≤ (1 + ν) * Real.sqrt (a * b) := by
    have := mul_le_mul_of_nonneg_left hhi ha.le
    calc a * u ≤ a * ((1 + ν) * Real.sqrt (b / a)) := this
      _ = (1 + ν) * Real.sqrt (a * b) := by rw [← haus]; ring
  refine ⟨⟨hlo, hhi⟩, ⟨?_, ?_⟩, mul_pos ha hu⟩
  · have h3 : (1 - ν) * ((1 - Kγ * d.epsS) * GamTopG d) ≤ (1 - ν) * Real.sqrt (a * b) :=
      mul_le_mul_of_nonneg_left hγlo (by linarith)
    have h4 : (1 - (2 * Kγ + d.L.kLogCoef) * d.epsS) * GamTopG d ≤
        (1 - ν) * ((1 - Kγ * d.epsS) * GamTopG d) := by
      have : (1 - (2 * Kγ + d.L.kLogCoef) * d.epsS) ≤ (1 - ν) * (1 - Kγ * d.epsS) := by
        rw [hν_def]; nlinarith
      calc (1 - (2 * Kγ + d.L.kLogCoef) * d.epsS) * GamTopG d
          ≤ ((1 - ν) * (1 - Kγ * d.epsS)) * GamTopG d := mul_le_mul_of_nonneg_right this hΓ0
        _ = (1 - ν) * ((1 - Kγ * d.epsS) * GamTopG d) := by ring
    linarith
  · have h3 : (1 + ν) * Real.sqrt (a * b) ≤ (1 + ν) * ((1 + Kγ * d.epsS) * GamTopG d) :=
      mul_le_mul_of_nonneg_left hγhi (by linarith)
    have h4 : (1 + ν) * ((1 + Kγ * d.epsS) * GamTopG d) ≤
        (1 + (2 * Kγ + d.L.kLogCoef) * d.epsS) * GamTopG d := by
      have : (1 + ν) * (1 + Kγ * d.epsS) ≤ 1 + (2 * Kγ + d.L.kLogCoef) * d.epsS := by
        rw [hν_def]; nlinarith
      calc (1 + ν) * ((1 + Kγ * d.epsS) * GamTopG d)
          = ((1 + ν) * (1 + Kγ * d.epsS)) * GamTopG d := by ring
        _ ≤ (1 + (2 * Kγ + d.L.kLogCoef) * d.epsS) * GamTopG d :=
          mul_le_mul_of_nonneg_right this hΓ0
    linarith

end GrowthTrackReadback
end StageAux
end Skeleton
end AffineCore
