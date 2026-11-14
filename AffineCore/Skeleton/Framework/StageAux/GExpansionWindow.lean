/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GExpansion
import AffineCore.Skeleton.Framework.StageAux.GExpansionMain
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
# The growth-rate window along a growth run

We prove the claim `GWindowClaim` for leaf data in standing (`gWindow_claim_of`) and its version
with a larger constant (`gWindowAlong_of_le`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansionWindow

open BoxesGrowth Protocol Leaves GrowthReadings RecoverGTop GExpansion

/-- For leaf data in standing, the clock size `sigJ` of the previous stage is positive. -/
theorem sigJ_pos (d : LeafData) (hst : GenStanding d) : 0 < sigJ d := by
  have := hst.hH.sigma_pos d.j (by have := hst.one_le; omega)
  dsimp only [LeafData.S] at this
  exact this

/-- For leaf data in standing, the window claim `GWindowClaim` holds for every run and
constants. -/
private theorem gWindow_claim_of (d : LeafData) (hst : GenStanding d) (c : ℝ)
    (x : ℝ → StageState (d.j + 1)) (KA KE1CS Kog : ℝ) : GWindowClaim d c x KA KE1CS Kog := by
  intro _ hI1 hI2 hI3 hsm
  obtain ⟨hs0, hsε, hε4⟩ := sAngG_window d hst
  exact GExpansionMain.gWindowAlong_of (Icc (Readout.stageSetup d.pd d.j).tin c)
    (G := fun t ↦ GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
      (Fin.last d.j))
    (A := fun t ↦ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩)
    (ϑ := fun t ↦ BoxesGrowth.relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j))
    (sigJ_pos d hst) hs0 (by linarith) (fun t ht ↦ hI1 t ht) (fun t ht ↦ hI2 t ht)
    (fun t ht ↦ hI3 t ht) hsm

/-- For leaf data in standing, a growth run with the three inputs satisfies `GWindowAlong` with any
constant at least `KA + KE1CS + 2 Kog`. -/
theorem gWindowAlong_of_le (d : LeafData) (hst : GenStanding d) (c : ℝ)
    (x : ℝ → StageState (d.j + 1)) {KA KE1CS Kog K : ℝ} (hK : KA + KE1CS + 2 * Kog ≤ K)
    (hA : Along d c x) (hI1 : I1 d c x KA) (hI2 : I2 d c x Kog) (hI3 : I3 d c x KE1CS)
    (hsm : (KA + KE1CS + 2 * Kog) * d.epsS ≤ 1 / 2) : GWindowAlong d c x K := by
  intro t ht
  obtain ⟨hlo, hhi⟩ := gWindow_claim_of d hst c x KA KE1CS Kog hA hI1 hI2 hI3 hsm t ht
  have hε : 0 ≤ d.epsS := hst.hεs.le
  have hmono : (KA + KE1CS + 2 * Kog) * d.epsS ≤ K * d.epsS := mul_le_mul_of_nonneg_right hK hε
  exact ⟨by linarith, by linarith⟩

end GExpansionWindow
end StageAux
end Skeleton
end AffineCore
