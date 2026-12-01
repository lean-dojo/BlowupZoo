/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.GExpansionMain

public import AffineCore.Skeleton.Framework.StageAux.GExpansionWindow
import AffineCore.Skeleton.Framework.StageAux.GexpIdent
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# The rate window along a growth run

Along a growth run `a b = calGState sin (relTilt)` (`ab_eq_calG_sin`), so the window of `calGState`
and the relative tilt window give the window `GammaWindowAlong` for `sqrt (a b)` around `σ sin s`
(`gammaWindowAlong_of`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansionGamma

open BoxesGrowth Protocol Leaves GrowthReadings RecoverGTop GExpansion GExpansionArith

/-- From the three inputs and the identity `a b = calGState sin (relTilt)`, the rate window
`GammaWindowAlong` with constant `KA + 2 KE1CS + 2 Kog`. -/
private theorem gammaWindowAlong_of_ident (d : LeafData) (hst : GenStanding d) (c : ℝ)
    (x : ℝ → StageState (d.j + 1)) {KA KE1CS Kog : ℝ}
    (hI1 : I1 d c x KA) (hI2 : I2 d c x Kog) (hI3 : I3 d c x KE1CS)
    (hsm : (KA + KE1CS + 2 * Kog) * d.epsS ≤ 1 / 2)
    (hab : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
          Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
        calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
          Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j))) :
    GammaWindowAlong d c x (KA + 2 * KE1CS + 2 * Kog) := by
  intro t ht
  have hσ := GExpansionWindow.sigJ_pos d hst
  obtain ⟨hs0, hsε, hε4⟩ := sAngG_window d hst
  have hs1 : sAngG d ≤ 1 := by linarith
  have hsin : 0 < Real.sin (sAngG d) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  obtain ⟨hglo, hghi⟩ := GExpansionMain.gWindowAlong_of (Icc (Readout.stageSetup d.pd d.j).tin c)
    (G := fun t ↦ GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
      (Fin.last d.j))
    (A := fun t ↦ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩)
    (ϑ := fun t ↦ BoxesGrowth.relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j))
    hσ hs0 hs1 (fun t ht ↦ hI1 t ht) (fun t ht ↦ hI2 t ht) (fun t ht ↦ hI3 t ht) hsm t ht
  obtain ⟨h3lo, h3hi⟩ := hI3 t ht
  have h1 := hI1 t ht
  have h2 := hI2 t ht
  have hKA : 0 ≤ KA * d.epsS := (abs_nonneg _).trans h1
  have hK3 : 0 ≤ KE1CS * d.epsS := by nlinarith
  have hKog : 0 ≤ Kog * d.epsS := by
    have h0 : 0 ≤ Kog * d.epsS * (sigJ d ^ 2 * sAngG d) := (abs_nonneg _).trans h2
    have hσs : 0 < sigJ d ^ 2 * sAngG d := by positivity
    by_contra hneg
    have : Kog * d.epsS * (sigJ d ^ 2 * sAngG d) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hσs
    linarith
  have hK31 : KE1CS * d.epsS ≤ 1 := by linarith
  have hK1 : (KA + KE1CS + 2 * Kog) * d.epsS ≤ 1 := by linarith
  have hr := sin_ratio_window hs0 hs1 h3hi h3lo hK31
  have hg : 1 - (KA + KE1CS + 2 * Kog) * d.epsS ≤
      calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) /
        (sigJ d ^ 2 * Real.sin (sAngG d)) ∧
      calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) /
        (sigJ d ^ 2 * Real.sin (sAngG d)) ≤ 1 + (KA + KE1CS + 2 * Kog) * d.epsS := ⟨hglo, hghi⟩
  have hw := gamma_window hst.hεs.le (by nlinarith : 0 ≤ KA + KE1CS + 2 * Kog)
    (by nlinarith : 0 ≤ KE1CS) hK1 hK31 hg hr
  rw [hab t ht]
  have hratio := sqrt_ratio_eq
    (G := calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j))
    (sϑ := Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j))) hσ hsin
  have hpos : 0 < sigJ d * Real.sin (sAngG d) := mul_pos hσ hsin
  rw [← div_le_iff₀ hpos, ← le_div_iff₀ hpos, hratio]
  · exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- Along a growth run, `acoef · bcoef = calGState · sin (relTilt)` for the new layer. -/
private theorem ab_eq_calG_sin (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} (hA : Along d c x) {t : ℝ}
    (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
        Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
      calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
        Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) := by
  obtain ⟨hx, hx0, hass, hF⟩ := hA
  obtain ⟨-, -, hnorm, hN⟩ := GexpIdent.charts_of d hst ⟨hx, hx0, hass⟩ ht
  rw [GexpIdent.acoef_top_eq d hst ⟨hx, hx0, hass⟩ ht, GexpIdent.bcoef_top_eq d hst (hF t ht)]
  field_simp

/-- For leaf data in standing, a growth run with the three inputs satisfies `GammaWindowAlong` with
constant `KA + 2 KE1CS + 2 Kog`. -/
private theorem gammaWindowAlong_of (d : LeafData) (hst : GenStanding d) (c : ℝ)
    (x : ℝ → StageState (d.j + 1)) {KA KE1CS Kog : ℝ}
    (hA : Along d c x) (hI1 : I1 d c x KA) (hI2 : I2 d c x Kog) (hI3 : I3 d c x KE1CS)
    (hsm : (KA + KE1CS + 2 * Kog) * d.epsS ≤ 1 / 2) :
    GammaWindowAlong d c x (KA + 2 * KE1CS + 2 * Kog) :=
  gammaWindowAlong_of_ident d hst c x hI1 hI2 hI3 hsm (fun _ ht ↦ ab_eq_calG_sin d hst hA ht)

/-- `gammaWindowAlong_of` with any larger constant. -/
theorem gammaWindowAlong_of_le (d : LeafData) (hst : GenStanding d) (c : ℝ)
    (x : ℝ → StageState (d.j + 1)) {KA KE1CS Kog K : ℝ} (hK : KA + 2 * KE1CS + 2 * Kog ≤ K)
    (hA : Along d c x) (hI1 : I1 d c x KA) (hI2 : I2 d c x Kog) (hI3 : I3 d c x KE1CS)
    (hsm : (KA + KE1CS + 2 * Kog) * d.epsS ≤ 1 / 2) : GammaWindowAlong d c x K := by
  intro t ht
  obtain ⟨hlo, hhi⟩ := gammaWindowAlong_of d hst c x hA hI1 hI2 hI3 hsm t ht
  have hε : 0 ≤ d.epsS := hst.hεs.le
  obtain ⟨hs0, hsε, hε4⟩ := sAngG_window d hst
  have hΓ : 0 ≤ sigJ d * Real.sin (sAngG d) :=
    mul_nonneg (GExpansionWindow.sigJ_pos d hst).le
      (Real.sin_nonneg_of_nonneg_of_le_pi hs0.le (by linarith [Real.pi_gt_three]))
  have hmono : (KA + 2 * KE1CS + 2 * Kog) * d.epsS ≤ K * d.epsS := mul_le_mul_of_nonneg_right hK hε
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hΓ) hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hΓ)

end GExpansionGamma
end StageAux
end Skeleton
end AffineCore
