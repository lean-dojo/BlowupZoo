/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Framework.StageAux.BlendTrackLetters
import AffineCore.Skeleton.Framework.StageAux.BlendGammaOfStanding
import AffineCore.Skeleton.Framework.StageAux.TrackLettersTopPair
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# The tracking letters of step B in standing

`letters_of_standing` checks the inequalities `BlendTrackReadback.Letters` in standing, from the
bounds of `BlendGammaOfStanding` on `sqrt(a b)` and the top-pair bound
`TrackLettersTopPair.topPair_le`.
-/

public section

noncomputable section

namespace AffineCore.Skeleton.StageAux.BlendTrackLettersOfStanding

/-- In standing the letters of the tracking of step B hold. -/
theorem letters_of_standing (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    BlendTrackReadback.Letters d where
  epsS_le_one := hst.hsmall.epss_le_one
  gam_lo := BlendGammaOfStanding.gam_lo_of_standing d hst
  gam_hi := BlendGammaOfStanding.gam_hi_of_standing d hst
  topPair := TrackLettersTopPair.topPair_le d hst

end AffineCore.Skeleton.StageAux.BlendTrackLettersOfStanding

end
