/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.GExpansionMain

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GExpansionWindow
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The growth-rate window around `A κ`

`gWindowAkappaAlong_of`: for leaf data in standing, a growth run with the four inputs `I1` to `I4`
satisfies `GWindowAkappaAlong`, the relative window of `calGState` around the previous gradient
times the covector length times the sine of the relative tilt.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansionWindowAk

open BoxesGrowth Protocol Leaves GrowthReadings RecoverGTop GExpansion

/-- The covector input `I4` is monotone in its constant. -/
theorem I4_mono (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) {K K' : ℝ} (hK : K ≤ K')
    (hε : 0 ≤ d.epsS) (h : I4 d c x K) : I4 d c x K' := by
  intro t ht
  obtain ⟨hlo, hhi⟩ := h t ht
  have hm : K * d.epsS ≤ K' * d.epsS := mul_le_mul_of_nonneg_right hK hε
  exact ⟨le_trans (Real.exp_le_exp.2 (by linarith)) hlo, hhi.trans (Real.exp_le_exp.2 hm)⟩

/-- For leaf data in standing, the four inputs with `(KA + KE1CS + 2 Kog + Krho) εs ≤ 1/4` give
`GWindowAkappaAlong` with constant `2 (KA + KE1CS + 2 Kog + Krho) + 2`. -/
theorem gWindowAkappaAlong_of (d : LeafData) (hst : GenStanding d) (c : ℝ)
    (x : ℝ → StageState (d.j + 1)) {KA KE1CS Kog Krho : ℝ}
    (hI1 : I1 d c x KA) (hI2 : I2 d c x Kog) (hI3 : I3 d c x KE1CS)
    (hI4 : I4 d c x Krho) (hsm : (KA + KE1CS + 2 * Kog + Krho) * d.epsS ≤ 1 / 4) :
    GWindowAkappaAlong d c x (2 * (KA + KE1CS + 2 * Kog + Krho) + 2) := by
  intro t ht
  obtain ⟨hs0, hsε, hε4⟩ := sAngG_window d hst
  obtain ⟨h3lo, h3hi⟩ := hI3 t ht
  obtain ⟨h4lo, h4hi⟩ := hI4 t ht
  exact GExpansionMain.gWindowAroundAkappa KA KE1CS Kog Krho d.epsS (sigJ d) (sAngG d) _ _
    (calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) -
      Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ *
        Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)))
    _ _ (GExpansionWindow.sigJ_pos d hst) hs0 (by linarith) hst.hεs.le hsm (by ring) (hI1 t ht)
    (hI2 t ht) h3lo h3hi h4lo h4hi

end GExpansionWindowAk
end StageAux
end Skeleton
end AffineCore
