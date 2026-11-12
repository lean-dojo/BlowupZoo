/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Readings
import BoussinesqBlowup.Hypotheses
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
# The vertical component of the gradient below the top

The vertical component of `Gbelow` seen above the top layer is a sum of nonpositive terms when the
amplitudes `Θ` are negative and the covectors point upwards. So the top layer alone, together with
the base, bounds `-Gbelow 1` and the norm of `Gbelow` from below (`top_add_base_le_neg_Gbelow_snd`,
`top_le_norm_Gbelow`). The clock bounds use this to read `σ²` off the top layer.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ClockProj

/-- The vertical component of the base direction is `cos ψ`. -/
theorem baseDir_snd {m : ℕ} (x : StageState m) : (Readings.baseDir x) 1 = Real.cos x.psi := by
  rw [Readings.baseDir_eq, (Mat2.unitAt_coord _).2, Real.cos_neg]

/-- The vertical component of the full gradient `Gbelow` (all layers included) is
`-A0 cos ψ + Σ ramp_i Θ_i N_i ζ_i 1`. -/
private theorem Gbelow_snd {n : ℕ} (eta : ℝ → ℝ) (Q : Planting (n + 1)) (t : ℝ)
    (x : StageState (n + 1)) :
    (Readings.Gbelow eta Q t x (n + 2)) 1 =
      -(Q.A0 * (Readings.baseDir x) 1) +
        ∑ i : Fin (n + 1), Readings.ramp eta Q t i * x.Theta i * Q.Nlay i *
          (Readings.zeta Q x i) 1 := by
  unfold Readings.Gbelow
  have hterm : ∀ i : Fin (n + 1), (if i.val + 1 < n + 2 then
      (Readings.ramp eta Q t i * x.Theta i * Q.Nlay i) • Readings.zeta Q x i else 0) =
      (Readings.ramp eta Q t i * x.Theta i * Q.Nlay i) • Readings.zeta Q x i :=
    fun i ↦ ite_eq_left (by omega)
  simp only [hterm, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  rw [R2.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]

/-- With ramps, frequencies and vertical covector components nonnegative and all `Θ ≤ 0`, the top
layer's term `ramp N Pamp ζ 1` plus `A0 cos ψ` is at most `-(Gbelow 1)`. -/
private theorem top_add_base_le_neg_Gbelow_snd {n : ℕ} (eta : ℝ → ℝ) (Q : Planting (n + 1)) (t : ℝ)
    (x : StageState (n + 1)) (hw : ∀ i, 0 ≤ Readings.ramp eta Q t i) (hN : ∀ i, 0 ≤ Q.Nlay i)
    (hTh : ∀ i, x.Theta i ≤ 0) (hz2 : ∀ i, 0 ≤ (Readings.zeta Q x i) 1) :
    Readings.ramp eta Q t (Fin.last n) * Q.Nlay (Fin.last n) * Readings.Pamp x (Fin.last n) *
          (Readings.zeta Q x (Fin.last n)) 1 +
        Q.A0 * (Readings.baseDir x) 1 ≤
      -((Readings.Gbelow eta Q t x (n + 2)) 1) := by
  rw [Gbelow_snd, neg_add, neg_neg, ← Finset.sum_neg_distrib]
  have hterm : ∀ i : Fin (n + 1), 0 ≤
      -(Readings.ramp eta Q t i * x.Theta i * Q.Nlay i * (Readings.zeta Q x i) 1) := by
    intro i
    have : 0 ≤ Readings.ramp eta Q t i * -(x.Theta i) * Q.Nlay i * (Readings.zeta Q x i) 1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (hw i) (by linarith [hTh i])) (hN i)) (hz2 i)
    linarith
  have hsum : -(Readings.ramp eta Q t (Fin.last n) * x.Theta (Fin.last n) * Q.Nlay (Fin.last n) *
        (Readings.zeta Q x (Fin.last n)) 1) ≤
      ∑ i : Fin (n + 1), -(Readings.ramp eta Q t i * x.Theta i * Q.Nlay i *
        (Readings.zeta Q x i) 1) :=
    Finset.single_le_sum (f := fun i ↦ -(Readings.ramp eta Q t i * x.Theta i * Q.Nlay i *
      (Readings.zeta Q x i) 1)) (fun i _ ↦ hterm i) (Finset.mem_univ (Fin.last n))
  unfold Readings.Pamp
  linarith

/-- Under the same signs and `A0 ≥ 0`, `cos ψ ≥ 0`, the top layer's term `ramp N Pamp ζ 1` is at
most the norm of the full gradient `Gbelow`. -/
theorem top_le_norm_Gbelow {n : ℕ} (eta : ℝ → ℝ) (Q : Planting (n + 1)) (t : ℝ)
    (x : StageState (n + 1)) (hw : ∀ i, 0 ≤ Readings.ramp eta Q t i) (hN : ∀ i, 0 ≤ Q.Nlay i)
    (hTh : ∀ i, x.Theta i ≤ 0) (hz2 : ∀ i, 0 ≤ (Readings.zeta Q x i) 1) (hA0 : 0 ≤ Q.A0)
    (hb : 0 ≤ (Readings.baseDir x) 1) :
    Readings.ramp eta Q t (Fin.last n) * Q.Nlay (Fin.last n) * Readings.Pamp x (Fin.last n) *
        (Readings.zeta Q x (Fin.last n)) 1 ≤
      ‖Readings.Gbelow eta Q t x (n + 2)‖ := by
  have h := top_add_base_le_neg_Gbelow_snd eta Q t x hw hN hTh hz2
  have hn := BoussinesqBlowup.abs_apply_le_norm (Readings.Gbelow eta Q t x (n + 2)) 1
  have hab : -((Readings.Gbelow eta Q t x (n + 2)) 1) ≤ |(Readings.Gbelow eta Q t x (n + 2)) 1| :=
    neg_le_abs _
  nlinarith [mul_nonneg hA0 hb]

end ClockProj
end StageAux
end Skeleton
end AffineCore
