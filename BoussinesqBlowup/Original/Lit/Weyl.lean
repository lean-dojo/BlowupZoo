/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.Elliptic.Classical.Harmonic.MathlibBridge

public import BoussinesqBlowup.Original.Hypotheses
import PDE.Elliptic.Regularity.Interior.Weyl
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
# Weyl's lemma in the plane

Proves the field `weyl` of `PotentialTheoryR2`: a locally integrable function on the plane whose
pairing with `Δφ` vanishes for every smooth compactly supported test function `φ` agrees almost
everywhere with a function harmonic on the whole plane. The proof is LeanPDE's Weyl lemma
`LaplacianEquation.exists_isHarmonicPDE_ae_eq_of_integral_laplacian_eq_zero`, applied with the
whole plane as domain after its coordinate Laplacian is rewritten as Mathlib's `Δ`.

## References

* H. Weyl, *The method of orthogonal projection in potential theory*, Duke Math. J. 7 (1940),
  411–444, [doi:10.1215/S0012-7094-40-00725-6](https://doi.org/10.1215/S0012-7094-40-00725-6).
  Square-integrable vector fields that are weakly divergence free and weakly curl free have
  derivatives of every order and harmonic components; the paper works in space and treats the
  plane briefly at the end.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Lit

/-- Weyl's lemma on the whole plane: if `v` is locally integrable and `∫ v Δφ = 0` for every
smooth compactly supported `φ`, then `v` equals a function harmonic on all of `R2` almost
everywhere. -/
theorem weyl : ∀ v : R2 → ℝ, LocallyIntegrable v volume →
    (∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, v x * Δ φ x = 0) →
    ∃ h : R2 → ℝ, HarmonicOnNhd h univ ∧ v =ᵐ[volume] h := by
  intro v hv hweak
  obtain ⟨h, hh, hae⟩ := LaplacianEquation.exists_isHarmonicPDE_ae_eq_of_integral_laplacian_eq_zero
    (Ω := ⊤) (hv.locallyIntegrableOn _) fun φ ↦ by
      rw [← hweak φ φ.contDiff φ.hasCompactSupport]
      congr 1
      funext x
      rw [(φ.contDiff.contDiffAt.of_le (by norm_cast)).coordinate_laplacian_eq_laplacian]
  refine ⟨h, ?_, by simpa using hae⟩
  simpa using hh.harmonicOnNhd (⊤ : TopologicalSpace.Opens R2).isOpen

end BoussinesqBlowup.Lit
