/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Propagator
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

public import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# A floor for the growth coefficient from one dominant older layer

Lower bound on the growth coefficient `Readings.acoef` of a layer `i` when one older layer `p`
carries most of the temperature gradient below it. Each term of `Gbelow` paired with `ζ_i^⊥` is
bounded by `|ζ_i|` times the ramped gradient size of its layer (`abs_inner_perp_term_le`), the base
contributes at most `|ζ_i| |A0|`, and the term of layer `p` is `|ζ_i|` times its ramped gradient
times the sine of the angle between the two covectors. Dividing by `N_i |ζ_i|²` gives
`acoef_floor_two`, which the growth and blend boxes use to keep `acoef` positive and bounded below.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace AcoefFloorAbs

open GrowthReadings

/-- One term of `Gbelow` seen by layer `i`: pairing `ζ_i^⊥` with the gradient `ramp_k Θ_k N_k ζ_k`
of layer `k` gives at most `‖ζ_i‖ |ramp_k Aamp_k|` in absolute value. -/
private theorem abs_inner_perp_term_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m) (i k : Fin m) :
    |inner ℝ (Mat2.perp (Readings.zeta P y i))
        ((Readings.ramp eta P t k * y.Theta k * P.Nlay k) • Readings.zeta P y k)| ≤
      ‖Readings.zeta P y i‖ * |Readings.ramp eta P t k * Readings.Aamp P y k| := by
  rw [inner_smul_right, abs_mul]
  have hcs := abs_real_inner_le_norm (Mat2.perp (Readings.zeta P y i)) (Readings.zeta P y k)
  rw [Mat2.norm_perp_eq] at hcs
  have hA : |Readings.ramp eta P t k * y.Theta k * P.Nlay k| * ‖Readings.zeta P y k‖ =
      |Readings.ramp eta P t k * Readings.Aamp P y k| := by
    unfold Readings.Aamp Readings.Pamp
    rw [abs_mul, abs_mul, abs_mul, show |Readings.ramp eta P t k| * |P.Nlay k *
        ‖Readings.zeta P y k‖ * -y.Theta k| =
      |Readings.ramp eta P t k| * (|P.Nlay k| * ‖Readings.zeta P y k‖ * |y.Theta k|) by
        rw [abs_mul, abs_mul, abs_neg, abs_norm]]
    ring
  calc |Readings.ramp eta P t k * y.Theta k * P.Nlay k| * |inner ℝ (Mat2.perp (Readings.zeta P y i))
        (Readings.zeta P y k)|
      ≤ |Readings.ramp eta P t k * y.Theta k * P.Nlay k| *
        (‖Readings.zeta P y i‖ * ‖Readings.zeta P y k‖) :=
        mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    _ = ‖Readings.zeta P y i‖ *
        (|Readings.ramp eta P t k * y.Theta k * P.Nlay k| * ‖Readings.zeta P y k‖) := by ring
    _ = _ := by rw [hA]

/-- The normal component of the field below layer `i` stays within `‖ζ i‖ (|A0| + K)` of the
contribution of layer `p`, where `K` bounds the amplitudes of the other layers below `i`. -/
theorem abs_neg_inner_perp_Gbelow_sub_le_two {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m) (i p : Fin m) (hp : p < i) (K : ℝ)
    (hζ2 : 0 < Readings.zeta P y i 1) (hζp2 : 0 < Readings.zeta P y p 1)
    (hK : ∑ k : Fin m, (if k < i ∧
      k ≠ p then |Readings.ramp eta P t k * Readings.Aamp P y k| else 0) ≤ K) :
    |-(inner ℝ (Mat2.perp (Readings.zeta P y i)) (Readings.Gbelow eta P t y (i.val + 1))) -
        ‖Readings.zeta P y i‖ * (Readings.ramp eta P t p * Readings.Aamp P y p *
          Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y p 0)))| ≤
      ‖Readings.zeta P y i‖ * (|P.A0| + K) := by
  set φi := Real.arcsin (Readings.ehat P y i 0)
  set φp := Real.arcsin (Readings.ehat P y p 0)
  set ni := ‖Readings.zeta P y i‖
  have hni0 : 0 ≤ ni := norm_nonneg _
  have hzi : Readings.zeta P y i = ni • Mat2.unitAt φi := chart_zeta_eq_smul_unitAt P y i hζ2
  have hzp : Readings.zeta P y p = ‖Readings.zeta P y p‖ • Mat2.unitAt φp :=
    chart_zeta_eq_smul_unitAt P y p hζp2
  have hperp : Mat2.perp (Readings.zeta P y i) = ni • Mat2.perp (Mat2.unitAt φi) := by
    conv_lhs => rw [hzi]
    rw [Mat2.perp_smul]
  set c : Fin m → ℝ := fun k ↦ Readings.ramp eta P t k * y.Theta k * P.Nlay k with hc
  have hG : Readings.Gbelow eta P t y (i.val + 1) = -(P.A0 • Readings.baseDir y) +
      ∑ k : Fin m, if k < i then c k • Readings.zeta P y k else 0 := by
    unfold Readings.Gbelow
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k < i
    · rw [ite_eq_left (by have := Fin.lt_def.1 hk; omega), ite_eq_left hk]
    · rw [ite_eq_right (by intro h; exact hk (Fin.lt_def.2 (by omega))), ite_eq_right hk]
  have hbase : |inner ℝ (Mat2.perp (Readings.zeta P y i)) (P.A0 • Readings.baseDir y)| ≤
      ni * |P.A0| := by
    rw [inner_smul_right, abs_mul, hperp, inner_smul_left, Readings.baseDir_eq,
        ReadoutAlong.inner_perp_unitAt_unitAt_eq_sin]
    simp only [RCLike.conj_to_real]
    rw [abs_mul, abs_of_nonneg hni0]
    have hs := Real.abs_sin_le_one (φi - -y.psi)
    calc |P.A0| * (ni * |Real.sin (φi - -y.psi)|) ≤ |P.A0| * (ni * 1) := by gcongr
      _ = ni * |P.A0| := by ring
  have hpar : inner ℝ (Mat2.perp (Readings.zeta P y i)) (c p • Readings.zeta P y p) =
      -(ni * (Readings.ramp eta P t p * Readings.Aamp P y p * Real.sin (φi - φp))) := by
    rw [inner_smul_right, hperp, hzp, inner_smul_left, inner_smul_right,
        ReadoutAlong.inner_perp_unitAt_unitAt_eq_sin, hc]
    simp only [RCLike.conj_to_real]
    unfold Readings.Aamp Readings.Pamp
    ring
  have hrest : |∑ k : Fin m,
      (if k < i ∧
        k ≠ p then inner ℝ (Mat2.perp (Readings.zeta P y i)) (c k • Readings.zeta P y k) else 0)| ≤
      ni * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k : Fin m,
        |(if k < i ∧
          k ≠
          p then inner ℝ (Mat2.perp (Readings.zeta P y i)) (c k • Readings.zeta P y k) else 0)| ≤
        ni * (if k < i ∧ k ≠ p then |Readings.ramp eta P t k * Readings.Aamp P y k| else 0) := by
      intro k
      split_ifs with h
      · exact abs_inner_perp_term_le eta P t y i k
      · simp
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hK hni0
  have hsplit : ∑ k : Fin m,
      (if k < i then inner ℝ (Mat2.perp (Readings.zeta P y i)) (c k • Readings.zeta P y k) else 0) =
      inner ℝ (Mat2.perp (Readings.zeta P y i)) (c p • Readings.zeta P y p) +
      ∑ k : Fin m, (if k < i ∧ k ≠
        p then inner ℝ (Mat2.perp (Readings.zeta P y i)) (c k • Readings.zeta P y k) else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), ite_eq_left hp]
    congr 1
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p), ite_eq_right (by simp), add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkp : k ≠ p := (Finset.mem_erase.1 hk).1
    by_cases hki : k < i
    · rw [ite_eq_left hki, ite_eq_left ⟨hki, hkp⟩]
    · rw [ite_eq_right hki, ite_eq_right (fun h ↦ hki h.1)]
  have hsum : inner ℝ (Mat2.perp (Readings.zeta P y i)) (∑ k : Fin m, if k <
      i then c k • Readings.zeta P y k else 0) =
      ∑ k : Fin m,
        (if k <
          i then inner ℝ (Mat2.perp (Readings.zeta P y i)) (c k • Readings.zeta P y k) else 0) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rfl
    · rw [inner_zero_right]
  rw [hG, inner_add_right, inner_neg_right, hsum, hsplit, hpar]
  have hb := abs_le.1 hbase
  have hr := abs_le.1 hrest
  rw [abs_le]
  constructor <;> nlinarith

/-- One-sided form of `abs_neg_inner_perp_Gbelow_sub_le_two`: the numerator `-⟨ζ_i^⊥, Gbelow⟩` of
`acoef i` is at least `‖ζ_i‖` times the contribution of layer `p` minus `|A0|` and `K`. -/
private theorem neg_inner_perp_Gbelow_ge_two {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m)
    (i p : Fin m) (hp : p < i) (K : ℝ)
    (hζ2 : 0 < Readings.zeta P y i 1) (hζp2 : 0 < Readings.zeta P y p 1)
    (hK : ∑ k : Fin m, (if k < i ∧
      k ≠ p then |Readings.ramp eta P t k * Readings.Aamp P y k| else 0) ≤ K) :
    ‖Readings.zeta P y i‖ * (Readings.ramp eta P t p * Readings.Aamp P y p *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y p 0))
          - |P.A0| - K) ≤
      -(inner ℝ (Mat2.perp (Readings.zeta P y i)) (Readings.Gbelow eta P t y (i.val + 1))) := by
  have h := (abs_le.1 (abs_neg_inner_perp_Gbelow_sub_le_two eta P t y i p hp K hζ2 hζp2 hK)).1
  linarith

/-- Floor for the growth coefficient of layer `i`: if `g` bounds below the ramped gradient of an
older layer `p` times the sine of the angle between `ζ_i` and `ζ_p`, `K` bounds the other layers
below `i`, `g - |A0| - K ≥ 0` and `N_i ‖ζ_i‖ ≤ D`, then `(g - |A0| - K) / D ≤ acoef i`. -/
theorem acoef_floor_two {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i p : Fin m) (hp : p < i) (g K D : ℝ) (hnum : 0 ≤ g - |P.A0| - K)
    (hζ2 : 0 < Readings.zeta P y i 1) (hζp2 : 0 < Readings.zeta P y p 1)
    (hN : 0 < P.Nlay i) (hDcap : P.Nlay i * ‖Readings.zeta P y i‖ ≤ D)
    (hfloor : g ≤ Readings.ramp eta P t p * Readings.Aamp P y p *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y p 0)))
    (hK : ∑ k : Fin m, (if k < i ∧
      k ≠ p then |Readings.ramp eta P t k * Readings.Aamp P y k| else 0) ≤ K) :
    (g - |P.A0| - K) / D ≤ Readings.acoef eta P t y i := by
  have hζ : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hζ2; exact lt_irrefl _ hζ2
  have hn : 0 < ‖Readings.zeta P y i‖ := norm_pos_iff.2 hζ
  have hNζ : 0 < P.Nlay i * ‖Readings.zeta P y i‖ := mul_pos hN hn
  have hG := neg_inner_perp_Gbelow_ge_two eta P t y i p hp K hζ2 hζp2 hK
  unfold Readings.acoef
  calc (g - |P.A0| - K) / D ≤ (g - |P.A0| - K) / (P.Nlay i * ‖Readings.zeta P y i‖) :=
        div_le_div_of_nonneg_left hnum hNζ hDcap
    _ = ‖Readings.zeta P y i‖ * (g - |P.A0| - K) / (P.Nlay i * ‖Readings.zeta P y i‖ ^ 2) := by
        field_simp
    _ ≤ ‖Readings.zeta P y i‖ * (Readings.ramp eta P t p * Readings.Aamp P y p *
          Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y p 0))
            - |P.A0| - K) /
          (P.Nlay i * ‖Readings.zeta P y i‖ ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hn.le) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right hG (by positivity)

end AcoefFloorAbs
end StageAux
end Skeleton
end AffineCore
