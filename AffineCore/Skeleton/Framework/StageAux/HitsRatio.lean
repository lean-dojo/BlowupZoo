/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.TopPairSign

public import AffineCore.Skeleton.Framework.StageAux.SlopeSurrogate
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.Topology.Sheaves.Init

/-!
# The growing amplitude hits the target

`hits_of_ratio_window`: if along the growth flow the slope ratio stays above `rLo > 0` and `acoef`
above `aLo`, the amplitude of the new layer grows at least at the rate `aLo rLo u*₀`, so it reaches
the target by `tin + τ` when that rate times `τ` covers the log gap, and it is strictly increasing.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace HitsRatio

open TopPairSign HitsGrowth SlopeSurrogate SlopeRatio

/-- Along the growth flow with the slope ratio at least `rLo` and `acoef` at least `aLo`, the growth
amplitude reaches the target by `tin + τ` and is strictly increasing on `[tin, thor]`. -/
theorem hits_of_ratio_window (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : Protocol.StageSetup m) {us0 S0 rLo aLo τ : ℝ} (hus0 : 0 < us0) (hS0 : 0 < S0)
    (hrLo : 0 < rLo)
    (haLo : 0 < aLo)
    (hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin S.thor
      (S.virtualGrowth pr th))
    (hr : ∀ t ∈ Icc S.tin S.thor, rLo ≤ slopeRatio us0 S0 (Fin.last m) (S.virtualGrowth pr th t))
    (ha : ∀ t ∈ Ioo S.tin S.thor, aLo ≤
      Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m))
    (hb : ∀ t ∈ Ioo S.tin S.thor, 0 ≤ Readings.bcoef S.P (S.virtualGrowth pr th t) (Fin.last m))
    (hΘ0 : (S.virtualGrowth pr th S.tin).Theta (Fin.last m) = -S0)
    (hΩ0 : (S.virtualGrowth pr th S.tin).Omega (Fin.last m) < 0)
    (hstart : S.growthAmp pr th S.tin < S.inp.target)
    (hτ : 0 ≤ τ) (hfit : S.tin + τ ≤ S.thor)
    (hgap : Real.log (S.inp.target / S.growthAmp pr th S.tin) ≤ aLo * rLo * us0 * τ) :
    S.growthAmp pr th S.tin < S.inp.target ∧
      S.inp.target ≤ S.growthAmp pr th (S.tin + τ) ∧
      StrictMonoOn (S.growthAmp pr th) (Icc S.tin S.thor) := by
  have hΘneg : (S.virtualGrowth pr th S.tin).Theta (Fin.last m) < 0 := by rw [hΘ0]; linarith
  have hac : ∀ t ∈ Ioo S.tin S.thor, 0 <
      Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) :=
    fun t ht ↦ haLo.trans_le (ha t ht)
  have hsg := pair_neg_of_solvesOn hx (Fin.last m) hac hb hΘneg hΩ0
  have hmono := Pamp_monotoneOn hx (Fin.last m) hac hb hΘneg hΩ0
  have htin : S.tin ∈ Icc S.tin S.thor := ⟨le_rfl, by linarith⟩
  have hP0 : Readings.Pamp (S.virtualGrowth pr th S.tin) (Fin.last m) = S0 := by
    unfold Readings.Pamp; rw [hΘ0, neg_neg]
  have hPfloor : ∀ t ∈ Icc S.tin S.thor, S0 ≤
      Readings.Pamp (S.virtualGrowth pr th t) (Fin.last m) :=
    fun t ht ↦ hP0 ▸ hmono htin ht ht.1
  have hP : ∀ t ∈ Icc S.tin S.thor, 0 < S.growthAmp pr th t := fun t ht ↦ (hsg t ht).2.2.1
  have hwin : ∀ t ∈ Ioo S.tin S.thor,
      0 < Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) ∧
        0 < Readings.slope (S.virtualGrowth pr th t) (Fin.last m) ∧
        aLo * rLo * us0 ≤ Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) *
          Readings.slope (S.virtualGrowth pr th t) (Fin.last m) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hΘ : (S.virtualGrowth pr th t).Theta (Fin.last m) ≤ -(S0 / 2) := by
      have := hPfloor t ht'
      unfold Readings.Pamp at this
      linarith
    have hu : rLo * us0 ≤ Readings.slope (S.virtualGrowth pr th t) (Fin.last m) := by
      have h := hr t ht'
      rw [slopeRatio_eq_of_le (Fin.last m) hΘ, le_div_iff₀ hus0] at h
      exact h
    refine ⟨hac t ht, (hsg t ht').2.2.2, ?_⟩
    calc aLo * rLo * us0 = aLo * (rLo * us0) := by ring
      _ ≤ Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) *
          Readings.slope (S.virtualGrowth pr th t) (Fin.last m) :=
        mul_le_mul (ha t ht) hu (by positivity) (hac t ht).le
  have htarget : 0 < S.inp.target := (hP S.tin htin).trans hstart
  have hfit' := target_le_start_mul_exp (hP S.tin htin) htarget hgap
  exact hits_of_rate_window pr th S τ (aLo * rLo * us0) hx hP hwin hstart hτ hfit hfit'

end HitsRatio
end StageAux
end Skeleton
end AffineCore
