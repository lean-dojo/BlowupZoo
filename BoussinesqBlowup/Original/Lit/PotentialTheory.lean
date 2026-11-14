/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Hypotheses
import BoussinesqBlowup.Original.Lit.Newtonian
import BoussinesqBlowup.Original.Lit.Schauder
import BoussinesqBlowup.Original.Lit.HarmonicInterior
import BoussinesqBlowup.Original.Lit.Weyl
import BoussinesqBlowup.Original.Lit.SobolevEmbedding
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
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
# The potential theory proposition

Assembles `potential_theory_R2`, the proof of `PotentialTheoryR2` that the blowup theorem
`gradientBlowup_of_windows` takes as a hypothesis. Its five fields are proved one per module of the
literature layer: `newtonian`, `schauder`, `harmonicInterior`, `weyl` and `sobolevEmbedding`.

## How it works

Three of the fields come almost directly from LeanPDE: `harmonicInterior` from its interior
derivative bounds for harmonic functions, `weyl` from its Weyl lemma, and `sobolevEmbedding` from
its Hölder estimate in terms of two derivatives, each restated for iterated partials or for
Mathlib's `Δ`. The other two are proved here along classical lines. In `newtonian`, Mathlib's
derivatives of convolutions give smoothness and LeanPDE's planar fundamental solution gives
`Δ NF = F`. The gradient formula and `schauder` pass through the smoothed kernels `Greg δ` and the
limit `δ → 0`, and the Hölder bound for the second derivatives splits a difference into a near
part, a far part and a shell. The Bogovskii proposition `BogovskiiAnnulusR2` is proved
separately, by `bogovskii_annulus_R2`.
-/

public section

noncomputable section

namespace BoussinesqBlowup.Lit

/-- The five facts of planar potential theory that the construction reads: the Newtonian
potential, the Schauder estimate, interior bounds for harmonic functions, Weyl's lemma and the
Sobolev embedding, each supplied by its own module. -/
theorem potential_theory_R2 : PotentialTheoryR2 := by
  exact ⟨newtonian, schauder, harmonicInterior, weyl, sobolevEmbedding⟩

end BoussinesqBlowup.Lit
