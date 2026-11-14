/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Hypotheses
import PDE.Elliptic.Classical.Harmonic.IteratedDerivativeEstimates
import PDE.FDeriv.PartialDeriv.Norm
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Interior bounds for harmonic functions

Proves the field `harmonicInterior` of `PotentialTheoryR2`: a harmonic function bounded by `M` on
an open set has its iterated partial derivatives of order `k` bounded by `(2k/d)^k M` at points
whose closed `d`-ball lies in the set. The proof applies LeanPDE's
`IsHarmonicPDE.norm_iteratedFDeriv_le` with `k` nested balls of radius `d/k` and bounds each
iterated partial by the full derivative of the same order.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001,
  [doi:10.1007/978-3-642-61798-0](https://doi.org/10.1007/978-3-642-61798-0). Chapter 2,
  Laplace's Equation.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, [doi:10.1090/gsm/019](https://doi.org/10.1090/gsm/019).
  Section 2.2, Laplace's Equation.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Lit

open PDE

/-- Interior derivative bounds for harmonic functions in the plane: if `u` is harmonic on the open
set `Ω` and bounded by `M` there, and the closed `d`-ball about every point of `Ω'` lies in `Ω`,
then `|∂^w u x| ≤ (2 |w| / d)^|w| M` for every `x ∈ Ω'`. -/
theorem harmonicInterior : ∀ (u : R2 → ℝ) (Ω Ω' : Set R2) (d M : ℝ), 0 < d → IsOpen Ω →
    HarmonicOnNhd u Ω → (∀ x ∈ Ω', closedBall x d ⊆ Ω) → (∀ x ∈ Ω, |u x| ≤ M) →
    ∀ (w : List (Fin 2)) (x : R2), x ∈ Ω' →
      |iteratedPartialDeriv w u x| ≤ (2 * (w.length : ℝ) / d) ^ w.length * M := by
  intro u Ω Ω' d M hd hΩ hu hΩ' hM w x hx
  have hx0 : x ∈ Ω := hΩ' x hx (mem_closedBall_self hd.le)
  rcases eq_or_ne w [] with rfl | hw
  · simpa [iteratedPartialDeriv_word_pd] using hM x hx0
  have : Fact (0 < 2) := ⟨two_pos⟩
  have hu' := hu.isHarmonicPDE
  have hk : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.2 hw
  have hball : closedBall x (w.length * (d / w.length)) ⊆ Ω := by
    rw [mul_div_cancel₀ d hk.ne']
    exact hΩ' x hx
  have h := hu'.norm_iteratedFDeriv_le hΩ (div_pos hd hk) hball fun y hy ↦ hM y (hball hy)
  have hsmooth : ContDiffAt ℝ w.length u x :=
    ((hu'.contDiffOn_of_isOpen (m := ⊤) hΩ).contDiffAt (hΩ.mem_nhds hx0)).of_le
      (by exact_mod_cast le_top)
  rw [← Real.norm_eq_abs]
  refine (norm_iteratedPartialDeriv_le_norm_iteratedFDeriv w hsmooth).trans (h.trans_eq ?_)
  rw [div_pow, div_pow, mul_pow, Nat.cast_ofNat]
  field_simp

end BoussinesqBlowup.Lit
