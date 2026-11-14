/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics

public import AffineCore.Skeleton.Framework.PlantFacts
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
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The slope of a freshly planted layer

At the planting of a later stage the newest covector is `unitAt s` and the layer below it is flat.
`acoef_top_ge` bounds the coefficient `acoef` of the newest layer from below by the gradient of the
flat layer times `sin s`, minus the older gradients and the base, divided by the frequency.
`abs_Omega_top_le_of_floor` then caps the planted vorticity `ustar · Theta` using that floor.
-/

public section

noncomputable section

open Set BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace PlantingSlope

open Protocol

/-- `⟨perp (unitAt s), v⟩ = -cos s · v 0 + sin s · v 1`. -/
private theorem inner_perp_unitAt (s : ℝ) (v : R2) :
    inner ℝ (Mat2.perp (Mat2.unitAt s)) v = -(Real.cos s) * v 0 + Real.sin s * v 1 := by
  rw [inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2, (Mat2.unitAt_coord s).1,
    (Mat2.unitAt_coord s).2, neg_mul]

/-- `perp (unitAt s)` is a unit vector. -/
private theorem norm_perp_unitAt (s : ℝ) : ‖Mat2.perp (Mat2.unitAt s)‖ = 1 := by
  have hsq : ‖Mat2.perp (Mat2.unitAt s)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_coord, (Mat2.perp_coord _).1,
        (Mat2.perp_coord _).2,
      (Mat2.unitAt_coord s).1, (Mat2.unitAt_coord s).2, one_pow]
    nlinarith [Real.sin_sq_add_cos_sq s]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

/-- `|⟨perp (unitAt s), v⟩| ≤ ‖v‖`. -/
private theorem abs_inner_perp_unitAt_le (s : ℝ)
    (v : R2) : |inner ℝ (Mat2.perp (Mat2.unitAt s)) v| ≤ ‖v‖ := by
  have h := abs_real_inner_le_norm (Mat2.perp (Mat2.unitAt s)) v
  rwa [norm_perp_unitAt, one_mul] at h

/-- A vector with zero horizontal and nonnegative vertical coordinate has norm equal to its vertical
coordinate. -/
private theorem norm_eq_coord_one {v : R2} (h0 : v 0 = 0) (h1 : 0 ≤ v 1) : ‖v‖ = v 1 := by
  have hsq : ‖v‖ ^ 2 = v 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_coord, h0]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) h1).1 hsq

/-- If the newest covector is `unitAt s` and the layer below is flat with upward covector, then
`acoef` of the newest layer is at least `(Aamp below · sin s - K - |A0|) / N`, where `K` bounds the
older gradients. -/
theorem acoef_top_ge {n : ℕ} (eta : ℝ → ℝ) (P : Planting (n + 2)) (t : ℝ) (y : StageState (n + 2))
    (s K : ℝ) (htop : Readings.zeta P y (Fin.last (n + 1)) = Mat2.unitAt s)
    (hN : 0 < P.Nlay (Fin.last (n + 1)))
    (hζ0 : (Readings.zeta P y (Fin.last n).castSucc) 0 = 0)
    (hζ1 : 0 ≤ (Readings.zeta P y (Fin.last n).castSucc) 1)
    (hw : Readings.ramp eta P t (Fin.last n).castSucc = 1)
    (hK : ∑ i : Fin n, |Readings.ramp eta P t i.castSucc.castSucc * y.Theta i.castSucc.castSucc *
      P.Nlay i.castSucc.castSucc| * ‖Readings.zeta P y i.castSucc.castSucc‖ ≤ K) :
    (Readings.Aamp P y (Fin.last n).castSucc * Real.sin s - K - |P.A0|) /
      P.Nlay (Fin.last (n + 1)) ≤
      Readings.acoef eta P t y (Fin.last (n + 1)) := by
  unfold Readings.acoef
  rw [htop, Stage1Basics.norm_unitAt, one_pow, mul_one, Fin.val_last]
  apply div_le_div_of_nonneg_right _ hN.le
  set u : R2 := Mat2.perp (Mat2.unitAt s) with hu
  have hG : Readings.Gbelow eta P t y (n + 1 + 1) = -(P.A0 • Readings.baseDir y) +
      ∑ i : Fin (n + 1),
        (Readings.ramp eta P t i.castSucc * y.Theta i.castSucc * P.Nlay i.castSucc) •
        Readings.zeta P y i.castSucc := by
    unfold Readings.Gbelow
    congr 1
    rw [Fin.sum_univ_castSucc, ite_eq_right (by rw [Fin.val_last]; omega), add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (by rw [Fin.val_castSucc]; omega)]
  rw [hG, inner_add_right, inner_neg_right, inner_smul_right, inner_sum, Fin.sum_univ_castSucc]
  simp only [inner_smul_right]
  have hnorm : ‖Readings.zeta P y (Fin.last n).castSucc‖ =
      (Readings.zeta P y (Fin.last n).castSucc) 1 :=
    norm_eq_coord_one hζ0 hζ1
  have hpar : inner ℝ u (Readings.zeta P y (Fin.last n).castSucc) =
      Real.sin s * ‖Readings.zeta P y (Fin.last n).castSucc‖ := by
    rw [hu, inner_perp_unitAt, hζ0, hnorm]; ring
  have hA : Readings.ramp eta P t (Fin.last n).castSucc * y.Theta (Fin.last n).castSucc *
      P.Nlay (Fin.last n).castSucc * inner ℝ u (Readings.zeta P y (Fin.last n).castSucc) =
      -(Readings.Aamp P y (Fin.last n).castSucc * Real.sin s) := by
    rw [hw, hpar]
    unfold Readings.Aamp Readings.Pamp
    ring
  have hbase : |P.A0 * inner ℝ u (Readings.baseDir y)| ≤ |P.A0| := by
    rw [abs_mul]
    have h1 : |inner ℝ u (Readings.baseDir y)| ≤ 1 := by
      have := abs_inner_perp_unitAt_le s (Readings.baseDir y)
      rwa [Readings.baseDir_eq, Stage1Basics.norm_unitAt, ← Readings.baseDir_eq, ← hu] at this
    calc |P.A0| * |inner ℝ u (Readings.baseDir y)| ≤ |P.A0| * 1 := by gcongr
      _ = |P.A0| := mul_one _
  have hold : |∑ i : Fin n, Readings.ramp eta P t i.castSucc.castSucc *
      y.Theta i.castSucc.castSucc *
      P.Nlay i.castSucc.castSucc * inner ℝ u (Readings.zeta P y i.castSucc.castSucc)| ≤ K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hK)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_inner_perp_unitAt_le s _) (abs_nonneg _)
  rw [hA]
  have hb := abs_le.1 hbase
  have ho := abs_le.1 hold
  linarith

/-- If `acoef` of the newest layer is at least `aLo > 0` and its vorticity is `ustar · Theta`, then
`|Omega|` is at most any cap on `sqrt (N sin s / aLo) · |Theta|`. -/
theorem abs_Omega_top_le_of_floor {n : ℕ} (eta : ℝ → ℝ) (P : Planting (n + 2)) (t : ℝ)
    (y : StageState (n + 2)) (s : ℝ) {aLo cap : ℝ}
    (htop : Readings.zeta P y (Fin.last (n + 1)) = Mat2.unitAt s)
    (haLo : 0 < aLo) (hNs : 0 ≤ P.Nlay (Fin.last (n + 1)) * Real.sin s)
    (hfloor : aLo ≤ Readings.acoef eta P t y (Fin.last (n + 1)))
    (hΩ : y.Omega (Fin.last (n + 1)) = Readings.ustar eta P t y (Fin.last (n + 1)) *
      y.Theta (Fin.last (n + 1)))
    (hcap : Real.sqrt (P.Nlay (Fin.last (n + 1)) * Real.sin s / aLo) *
      |y.Theta (Fin.last (n + 1))| ≤ cap) :
    |y.Omega (Fin.last (n + 1))| ≤ cap := by
  have hb : Readings.bcoef P y (Fin.last (n + 1)) = P.Nlay (Fin.last (n + 1)) * Real.sin s := by
    unfold Readings.bcoef; rw [htop, (Mat2.unitAt_coord s).1]
  have hus : Readings.ustar eta P t y (Fin.last (n + 1)) ≤
      Real.sqrt (P.Nlay (Fin.last (n + 1)) * Real.sin s / aLo) := by
    unfold Readings.ustar
    rw [hb]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hNs haLo hfloor)
  have hus0 : 0 ≤ Readings.ustar eta P t y (Fin.last (n + 1)) := Real.sqrt_nonneg _
  rw [hΩ, abs_mul, abs_of_nonneg hus0]
  exact (mul_le_mul_of_nonneg_right hus (abs_nonneg _)).trans hcap

end PlantingSlope
end StageAux
end Skeleton
end AffineCore
