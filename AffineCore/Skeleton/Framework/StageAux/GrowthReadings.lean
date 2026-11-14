/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.Angles
import AffineCore.Skeleton.Framework.StageAux.RecoverG
public import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Readings of the coefficients in tilt charts, and their derivatives

When the covectors point upwards, each layer has a tilt chart `arcsin (ehat 0)`. In these charts the
normal gradient seen by layer `i` is `|ζ_i| calGState`, with `calGState` the base and each layer
below times the sine of its angle to `i` (`neg_inner_perp_Gbelow`), so `acoef = calGState / (N |ζ|)`
and `bcoef = N |ζ| sin (tilt)`. This gives floors and ceilings for the coefficients and for the
slope `u*` from windows on the amplitudes and angles. The second half computes derivatives along a
solution of the stage field: of the base direction, the ramps, `Gbelow`, `bcoef`, `acoef`, `u*`,
`Aamp` and `calGState`, and the continuity of these readings, with bounds on the rates used by the
growth and blend boxes.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GrowthReadings

/-- A covector with positive vertical component is its length times `unitAt` of its tilt chart. -/
theorem chart_zeta_eq_smul_unitAt {m : ℕ} (P : Planting m) (y : StageState m) (i : Fin m)
    (hζ2 : 0 < Readings.zeta P y i 1) :
    Readings.zeta P y i = ‖Readings.zeta P y i‖ • Mat2.unitAt (Real.arcsin
      (Readings.ehat P y i 0)) := by
  have hζ : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hζ2; exact lt_irrefl _ hζ2
  rw [← Angles.ehat_eq_unitAt_arcsin P y i hζ2]
  change Readings.zeta P y i = ‖Readings.zeta P y i‖ •
    ((1 / ‖Readings.zeta P y i‖) • Readings.zeta P y i)
  rw [smul_smul, mul_one_div_cancel (norm_ne_zero_iff.2 hζ), one_smul]

/-- The normal gradient seen by layer `i` per unit `|ζ_i|`: `A0 sin (tilt_i + ψ)` plus, for each
layer `k` below, `ramp_k Aamp_k` times the sine of the angle between `k` and `i`. -/
@[expose]
def calGState {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m) (i : Fin m) : ℝ :=
  P.A0 * Real.sin (Real.arcsin (Readings.ehat P y i 0) + y.psi) +
    ∑ k : Fin m, if k < i then
      Readings.ramp eta P t k * Readings.Aamp P y k *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y k 0))
      else 0

/-- With upward covectors, `-⟨ζ_i^⊥, Gbelow⟩ = |ζ_i| calGState`. -/
private theorem neg_inner_perp_Gbelow {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m) (i : Fin m) (hζ2 : 0 < Readings.zeta P y i 1)
    (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P y k 1) :
    -(inner ℝ (Mat2.perp (Readings.zeta P y i)) (Readings.Gbelow eta P t y (i.val + 1))) =
      ‖Readings.zeta P y i‖ * calGState eta P t y i := by
  set φi := Real.arcsin (Readings.ehat P y i 0)
  have hzi : Readings.zeta P y i = ‖Readings.zeta P y i‖ • Mat2.unitAt φi :=
    chart_zeta_eq_smul_unitAt P y i hζ2
  have hperp : Mat2.perp (Readings.zeta P y i) = ‖Readings.zeta P y i‖ • Mat2.perp
    (Mat2.unitAt φi) := by
    conv_lhs => rw [hzi]
    rw [Mat2.perp_smul]
  have hterm : ∀ k : Fin m,
      inner ℝ (‖Readings.zeta P y i‖ • Mat2.perp (Mat2.unitAt φi))
        (if k.val + 1 < i.val + 1 then
          (Readings.ramp eta P t k * y.Theta k * P.Nlay k) • Readings.zeta P y k else 0) =
      -(‖Readings.zeta P y i‖ * (if k < i then
          Readings.ramp eta P t k * Readings.Aamp P y k *
            Real.sin (φi - Real.arcsin (Readings.ehat P y k 0)) else 0)) := by
    intro k
    by_cases hk : k < i
    · have hk' : k.val + 1 < i.val + 1 := by have := Fin.lt_def.1 hk; omega
      rw [ite_eq_left hk', ite_eq_left hk]
      set φk := Real.arcsin (Readings.ehat P y k 0)
      have hzk : Readings.zeta P y k = ‖Readings.zeta P y k‖ • Mat2.unitAt φk :=
        chart_zeta_eq_smul_unitAt P y k (hchart k hk)
      rw [inner_smul_right, hzk, inner_smul_right, inner_smul_left,
          ReadoutAlong.inner_perp_unitAt_unitAt_eq_sin]
      simp only [RCLike.conj_to_real]
      unfold Readings.Aamp Readings.Pamp
      ring
    · have hk' : ¬ (k.val + 1 < i.val + 1) := by grind
      rw [ite_eq_right hk', ite_eq_right hk, inner_zero_right]; ring
  unfold Readings.Gbelow calGState
  rw [hperp, inner_add_right, inner_neg_right, inner_smul_right, inner_sum,
    Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_neg_distrib, ← Finset.mul_sum,
    Readings.baseDir_eq, inner_smul_left, ReadoutAlong.inner_perp_unitAt_unitAt_eq_sin,
      sub_neg_eq_add]
  simp only [RCLike.conj_to_real]
  ring

/-- With upward covectors, `acoef = calGState / (N |ζ|)`. -/
theorem acoef_eq_calGState_div {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) (hζ2 : 0 < Readings.zeta P y i 1)
    (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P y k 1) :
    Readings.acoef eta P t y i = calGState eta P t y i / (P.Nlay i * ‖Readings.zeta P y i‖) := by
  have hζ : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hζ2; exact lt_irrefl _ hζ2
  have hn : ‖Readings.zeta P y i‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  unfold Readings.acoef
  rw [neg_inner_perp_Gbelow eta P t y i hζ2 hchart]
  by_cases hN : P.Nlay i = 0
  · rw [hN]; simp
  · field_simp

/-- `calGState ≤ B0 + Σ cap k` when the base term is at most `B0` and each layer term at most
`cap k`. -/
private theorem calGState_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) (B0 : ℝ) (cap : Fin m → ℝ)
    (h0 : P.A0 * Real.sin (Real.arcsin (Readings.ehat P y i 0) + y.psi) ≤ B0)
    (hk : ∀ k : Fin m, k < i → Readings.ramp eta P t k * Readings.Aamp P y k *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin
          (Readings.ehat P y k 0)) ≤ cap k) :
    calGState eta P t y i ≤ B0 + ∑ k : Fin m, if k < i then cap k else 0 := by
  unfold calGState
  have : (∑ k : Fin m, if k < i then Readings.ramp eta P t k * Readings.Aamp P y k *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin
          (Readings.ehat P y k 0)) else 0) ≤
      ∑ k : Fin m, if k < i then cap k else 0 :=
    Finset.sum_le_sum (fun k _ ↦ by split_ifs with h; exacts [hk k h, le_rfl])
  linarith

/-- `acoef ≤ (B0 + Σ cap k) / ℓ` when also `N |ζ| ≥ ℓ > 0`. -/
private theorem acoef_ceiling_of_windows {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m) (i : Fin m) (B0 ℓ : ℝ) (cap : Fin m → ℝ) (hℓ : 0 < ℓ)
    (hζ2 : 0 < Readings.zeta P y i 1) (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P y k 1)
    (hN : 0 < P.Nlay i) (hℓfloor : ℓ ≤ P.Nlay i * ‖Readings.zeta P y i‖)
    (hB : 0 ≤ B0 + ∑ k : Fin m, if k < i then cap k else 0)
    (h0 : P.A0 * Real.sin (Real.arcsin (Readings.ehat P y i 0) + y.psi) ≤ B0)
    (hk : ∀ k : Fin m, k < i → Readings.ramp eta P t k * Readings.Aamp P y k *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin
          (Readings.ehat P y k 0)) ≤ cap k) :
    Readings.acoef eta P t y i ≤ (B0 + ∑ k : Fin m, if k < i then cap k else 0) / ℓ := by
  have hζ : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hζ2; exact lt_irrefl _ hζ2
  have hn : 0 < ‖Readings.zeta P y i‖ := norm_pos_iff.2 hζ
  rw [acoef_eq_calGState_div eta P t y i hζ2 hchart]
  have hNζ : 0 < P.Nlay i * ‖Readings.zeta P y i‖ := mul_pos hN hn
  calc calGState eta P t y i / (P.Nlay i * ‖Readings.zeta P y i‖)
      ≤ (B0 + ∑ k : Fin m, if k < i then cap k else 0) / (P.Nlay i * ‖Readings.zeta P y i‖) :=
        div_le_div_of_nonneg_right (calGState_le eta P t y i B0 cap h0 hk) hNζ.le
    _ ≤ (B0 + ∑ k : Fin m, if k < i then cap k else 0) / ℓ
      := div_le_div_of_nonneg_left hB hℓ hℓfloor

/-- With nonnegative contributions of the other layers, the term of one layer `p` minus `|A0|` is at
most `calGState`. -/
theorem term_sub_abs_base_le_calGState {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m) (i p : Fin m) (hp : p < i)
    (hk : ∀ k : Fin m, k < i → 0 ≤ Readings.ramp eta P t k * Readings.Aamp P y k *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y k 0))) :
    Readings.ramp eta P t p * Readings.Aamp P y p *
          Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y p 0)) -
        |P.A0| ≤
      calGState eta P t y i := by
  unfold calGState
  have hle : (if p < i then Readings.ramp eta P t p * Readings.Aamp P y p *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin
          (Readings.ehat P y p 0)) else 0) ≤
      ∑ k : Fin m, if k < i then Readings.ramp eta P t k * Readings.Aamp P y k *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin
          (Readings.ehat P y k 0)) else 0 :=
    Finset.single_le_sum (f
      := fun k ↦ if k < i then Readings.ramp eta P t k * Readings.Aamp P y k *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y k 0)) else 0)
      (fun k _ ↦ by split_ifs with h; exacts [hk k h, le_rfl]) (Finset.mem_univ p)
  rw [ite_eq_left hp] at hle
  have hbase : -|P.A0| ≤ P.A0 * Real.sin (Real.arcsin (Readings.ehat P y i 0) + y.psi) := by
    have h1 := Real.neg_one_le_sin (Real.arcsin (Readings.ehat P y i 0) + y.psi)
    have h2 := Real.sin_le_one (Real.arcsin (Readings.ehat P y i 0) + y.psi)
    rcases le_or_gt 0 P.A0 with hA | hA
    · rw [abs_of_nonneg hA]; nlinarith
    · rw [abs_of_neg hA]; nlinarith
  linarith

/-- If the term of layer `p` is at least `g ≥ |A0|` and `N |ζ| ≤ D`, then
`(g - |A0|) / D ≤ acoef`. -/
theorem acoef_floor_of_windows_abs {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m) (i p : Fin m) (hp : p < i) (g D : ℝ) (hg : |P.A0| ≤ g)
    (hζ2 : 0 < Readings.zeta P y i 1) (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P y k 1)
    (hN : 0 < P.Nlay i) (hDcap : P.Nlay i * ‖Readings.zeta P y i‖ ≤ D)
    (hk : ∀ k : Fin m, k < i → 0 ≤ Readings.ramp eta P t k * Readings.Aamp P y k *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y k 0)))
    (hfloor : g ≤ Readings.ramp eta P t p * Readings.Aamp P y p *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y p 0))) :
    (g - |P.A0|) / D ≤ Readings.acoef eta P t y i := by
  have hζ : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hζ2; exact lt_irrefl _ hζ2
  have hn : 0 < ‖Readings.zeta P y i‖ := norm_pos_iff.2 hζ
  rw [acoef_eq_calGState_div eta P t y i hζ2 hchart]
  have hG : g - |P.A0| ≤ calGState eta P t y i :=
    le_trans (by linarith) (term_sub_abs_base_le_calGState eta P t y i p hp hk)
  have hNζ : 0 < P.Nlay i * ‖Readings.zeta P y i‖ := mul_pos hN hn
  have hg0 : 0 ≤ g - |P.A0| := by linarith
  calc (g - |P.A0|) / D ≤ (g - |P.A0|) / (P.Nlay i * ‖Readings.zeta P y i‖) :=
        div_le_div_of_nonneg_left hg0 hNζ hDcap
    _ ≤ calGState eta P t y i / (P.Nlay i * ‖Readings.zeta P y i‖) :=
        div_le_div_of_nonneg_right hG hNζ.le

/-- `acoef ≤ (|A0| + Σ cap k) / ℓ` with the base bounded by `|A0|`. -/
theorem acoef_ceiling_of_windows_abs {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m) (i : Fin m) (ℓ : ℝ) (cap : Fin m → ℝ) (hℓ : 0 < ℓ)
    (hζ2 : 0 < Readings.zeta P y i 1) (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P y k 1)
    (hN : 0 < P.Nlay i) (hℓfloor : ℓ ≤ P.Nlay i * ‖Readings.zeta P y i‖)
    (hB : 0 ≤ |P.A0| + ∑ k : Fin m, if k < i then cap k else 0)
    (hk : ∀ k : Fin m, k < i → Readings.ramp eta P t k * Readings.Aamp P y k *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin
          (Readings.ehat P y k 0)) ≤ cap k) :
    Readings.acoef eta P t y i ≤ (|P.A0| + ∑ k : Fin m, if k < i then cap k else 0) / ℓ := by
  refine acoef_ceiling_of_windows eta P t y i |P.A0| ℓ cap hℓ hζ2 hchart hN hℓfloor hB ?_ hk
  have h2 := Real.sin_le_one (Real.arcsin (Readings.ehat P y i 0) + y.psi)
  have h1 := Real.neg_one_le_sin (Real.arcsin (Readings.ehat P y i 0) + y.psi)
  rcases le_or_gt 0 P.A0 with hA | hA
  · rw [abs_of_nonneg hA]; nlinarith
  · rw [abs_of_neg hA]; nlinarith

/-- `bcoef = N |ζ| sin (tilt)`. -/
theorem bcoef_eq_chart {m : ℕ} (P : Planting m) (y : StageState m) (i : Fin m) :
    Readings.bcoef P y i = P.Nlay i * ‖Readings.zeta P y i‖ * Real.sin (Real.arcsin
      (Readings.ehat P y i 0)) := by
  have hb := abs_le.1 (Angles.abs_ehat_one_le_one P y i)
  unfold Readings.bcoef
  rw [Angles.zeta_one_eq_norm_mul_ehat_one P y i, Real.sin_arcsin hb.1 hb.2]
  ring

/-- The slope `u*` is positive when `acoef` and `bcoef` are. -/
theorem ustar_pos {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m) (i : Fin m)
    (ha : 0 < Readings.acoef eta P t y i) (hb : 0 < Readings.bcoef P y i) :
    0 < Readings.ustar eta P t y i := by
  unfold Readings.ustar
  exact Real.sqrt_pos.2 (div_pos hb ha)

/-- `u* ≤ sqrt (bHi / aLo)` from `aLo ≤ a` and `b ≤ bHi`. -/
theorem ustar_le_of_windows {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) (aLo bHi : ℝ) (haLo : 0 < aLo) (ha : aLo ≤ Readings.acoef eta P t y i)
    (hb0 : 0 ≤ Readings.bcoef P y i) (hb : Readings.bcoef P y i ≤ bHi) :
    Readings.ustar eta P t y i ≤ Real.sqrt (bHi / aLo) := by
  unfold Readings.ustar
  apply Real.sqrt_le_sqrt
  have hapos : 0 < Readings.acoef eta P t y i := haLo.trans_le ha
  calc Readings.bcoef P y i / Readings.acoef eta P t y i ≤ bHi / Readings.acoef eta P t y i :=
        div_le_div_of_nonneg_right hb hapos.le
    _ ≤ bHi / aLo := div_le_div_of_nonneg_left (hb0.trans hb) haLo ha

/-- `sqrt (bLo / aHi) ≤ u*` from `a ≤ aHi` and `bLo ≤ b`. -/
theorem le_ustar_of_windows {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) (aHi bLo : ℝ) (hbLo : 0 ≤ bLo) (ha0 : 0 < Readings.acoef eta P t y i)
    (ha : Readings.acoef eta P t y i ≤ aHi) (hb : bLo ≤ Readings.bcoef P y i) :
    Real.sqrt (bLo / aHi) ≤ Readings.ustar eta P t y i := by
  unfold Readings.ustar
  apply Real.sqrt_le_sqrt
  calc bLo / aHi ≤ bLo / Readings.acoef eta P t y i := div_le_div_of_nonneg_left hbLo ha0 ha
    _ ≤ Readings.bcoef P y i / Readings.acoef eta P t y i := div_le_div_of_nonneg_right hb ha0.le

end GrowthReadings
end StageAux
end Skeleton

namespace Mat2

/-- The derivative of `unitAt φ` along a differentiable angle is `-φ' (unitAt φ)^⊥`. -/
private theorem hasDerivAt_unitAt {φ : ℝ → ℝ} {φ' t : ℝ} (h : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ unitAt (φ s)) ((-φ') • perp (unitAt (φ t))) t := by
  unfold unitAt
  have h1 := ((Real.hasDerivAt_sin (φ t)).comp t h).smul_const (e 0 : R2)
  have h2 := ((Real.hasDerivAt_cos (φ t)).comp t h).smul_const (e 1 : R2)
  refine (h1.add h2).congr_deriv ?_
  obtain ⟨p0, p1⟩ := perp_coord (Real.sin (φ t) • e 0 + Real.cos (φ t) • e 1 : R2)
  apply ext_coord
  · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, p0]
    simp [e_apply]
    ring
  · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, p1]
    simp [e_apply]
    ring

end Mat2

namespace ODE

/-- The logarithmic derivative of `sqrt (fb / fa)` is half the difference of those of `fb` and
`fa`. -/
private theorem hasDerivAt_sqrt_div {fa fb : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt fa a' t)
    (hb : HasDerivAt fb b' t) (hapos : 0 < fa t) (hbpos : 0 < fb t) :
    HasDerivAt (fun s ↦ Real.sqrt (fb s / fa s))
      (Real.sqrt (fb t / fa t) * ((b' / fb t - a' / fa t) / 2)) t := by
  have hq := hb.div ha hapos.ne'
  have hqpos : 0 < fb t / fa t := div_pos hbpos hapos
  have hs := hq.sqrt hqpos.ne'
  refine hs.congr_deriv ?_
  simp only [Pi.div_apply]
  set S := Real.sqrt (fb t / fa t) with hS
  have hsq : S ^ 2 = fb t / fa t := by rw [hS]; exact Real.sq_sqrt hqpos.le
  have hSpos : 0 < S := by rw [hS]; exact Real.sqrt_pos.2 hqpos
  have hfa : fa t ≠ 0 := hapos.ne'
  have hfb : fb t ≠ 0 := hbpos.ne'
  have hsq' : S ^ 2 * fa t = fb t := by rw [hsq]; field_simp
  field_simp
  linear_combination (-(b' * fa t - fb t * a')) * hsq'

end ODE

namespace Along

/-- Along a solution of the stage field the base direction turns at the control rate: its derivative
is `u (baseDir)^⊥`. -/
private theorem hasDerivAt_baseDir {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s ↦ Readings.baseDir (x s)) (u t (x t) • Mat2.perp (Readings.baseDir
      (x t))) t := by
  have hψ : HasDerivAt (fun s ↦ -(x s).psi) (-(u t (x t))) t := (hasDerivAt_psi hx ht).neg
  have h := Mat2.hasDerivAt_unitAt hψ
  have hfun : (fun s ↦ Readings.baseDir (x s)) = fun s ↦ Mat2.unitAt (-(x s).psi) := by
    funext s; exact Readings.baseDir_eq (x s)
  rw [hfun, Readings.baseDir_eq]
  refine h.congr_deriv ?_
  rw [neg_neg]

/-- Along a solution, `bcoef_i` has derivative `N ζ_1 (feedbackIdx_i - u)`. -/
theorem hasDerivAt_bcoef {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hζ2 : Readings.zeta P (x t) i 1 ≠ 0) :
    HasDerivAt (fun s ↦ Readings.bcoef P (x s) i)
      (P.Nlay i * (Readings.zeta P (x t) i 1 * (Readings.feedbackIdx eta P t (x t) i - u t
        (x t)))) t := by
  unfold Readings.bcoef
  exact (hasDerivAt_zeta1_eq hx ht i hζ2).const_mul (P.Nlay i)

/-- The ramp of layer `i` has derivative `Γ_i η'(Γ_i (t - tin_i))`. -/
theorem hasDerivAt_ramp {m : ℕ} {eta eta' : ℝ → ℝ} (heta : ∀ y, HasDerivAt eta (eta' y) y)
    (P : Planting m) (t : ℝ) (i : Fin m) :
    HasDerivAt (fun s ↦ Readings.ramp eta P s i)
      (P.Gam i * eta' (P.Gam i * (t - P.tin i))) t := by
  unfold Readings.ramp
  have hin : HasDerivAt (fun s ↦ P.Gam i * (s - P.tin i)) (P.Gam i) t := by cas
  have := (heta (P.Gam i * (t - P.tin i))).comp t hin
  refine this.congr_deriv ?_
  ring

/-- Along a solution, the derivative of `Gbelow` in terms of the base rotation, the ramp rates and
the derivatives of the layer gradients. -/
theorem hasDerivAt_Gbelow {m : ℕ} {eta eta' : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (heta : ∀ y, HasDerivAt eta
      (eta' y) y)
    {t : ℝ} (ht : t ∈ Ioo a b) (j : ℕ) (hdet : ∀ i : Fin m, i.val + 1 < j → Mat2.det
      ((x t).M i) ≠ 0) :
    HasDerivAt (fun s ↦ Readings.Gbelow eta P s (x s) j)
      (-(P.A0 • (u t (x t) • Mat2.perp (Readings.baseDir (x t)))) +
        ∑ i : Fin m, if i.val + 1 < j then
          (Readings.ramp eta P t i * (x t).Theta i * P.Nlay i) •
            (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1))
              (Readings.zeta P (x t) i))) +
          ((P.Gam i * eta' (P.Gam i * (t - P.tin i)) * (x t).Theta i +
              Readings.ramp eta P t i * (Readings.acoef eta P t (x t) i *
                (x t).Omega i)) * P.Nlay i) •
            Readings.zeta P (x t) i
        else 0) t := by
  unfold Readings.Gbelow
  refine ((hasDerivAt_baseDir hx ht).const_smul P.A0).neg.add ?_
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (i : Fin m) (s : ℝ) ↦ if i.val + 1 < j then
      (Readings.ramp eta P s i * (x s).Theta i * P.Nlay i) • Readings.zeta P (x s) i else 0)
    (A' := fun (i : Fin m) ↦ if i.val + 1 < j then
          (Readings.ramp eta P t i * (x t).Theta i * P.Nlay i) •
            (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1))
              (Readings.zeta P (x t) i))) +
          ((P.Gam i * eta' (P.Gam i * (t - P.tin i)) * (x t).Theta i +
              Readings.ramp eta P t i * (Readings.acoef eta P t (x t) i *
                (x t).Omega i)) * P.Nlay i) •
            Readings.zeta P (x t) i
        else 0) (x := t) ?_
  · exact hsum
  intro i _
  by_cases hij : i.val + 1 < j
  · simp only [hij, ite_true]
    have hc := ((hasDerivAt_ramp heta P t i).mul (hasDerivAt_Theta hx ht i)).mul_const (P.Nlay i)
    have hz := hasDerivAt_zeta hx ht i (hdet i hij)
    exact hc.smul hz
  · simp only [hij, ite_false]
    exact hasDerivAt_const t 0

/-- The rotation `v ↦ v^⊥` commutes with differentiation. -/
private theorem hasDerivAt_perp_comp {v : ℝ → R2} {v' : R2} {t : ℝ} (h : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ Mat2.perp (v s)) (Mat2.perp v') t := by
  unfold Mat2.perp
  have h0 := Skeleton.StageAux.Stage1Basics.hasDerivAt_coord h 0
  have h1 := Skeleton.StageAux.Stage1Basics.hasDerivAt_coord h 1
  exact (h1.neg.smul_const (e 0 : R2)).add (h0.smul_const (e 1 : R2))

/-- Along a solution, the derivative of `acoef_i` by the quotient rule from those of `Gbelow` and
`ζ_i`. -/
theorem hasDerivAt_acoef {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x)
    {t : ℝ} (ht : t ∈ Ioo a b) (i : Fin m)
    (hζ : Readings.zeta P (x t) i ≠ 0) (hN : P.Nlay i ≠ 0)
    {G' : R2} (hG : HasDerivAt (fun s ↦ Readings.Gbelow eta P s (x s) (i.val + 1)) G' t) :
    HasDerivAt (fun s ↦ Readings.acoef eta P s (x s) i)
      ((-(inner ℝ (Mat2.perp (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t))
        (i.val + 1))
            (Readings.zeta P (x t) i)))) (Readings.Gbelow eta P t (x t) (i.val + 1)) +
          inner ℝ (Mat2.perp (Readings.zeta P (x t) i)) G') *
          (P.Nlay i * ‖Readings.zeta P (x t) i‖ ^ 2) -
        -(inner ℝ (Mat2.perp (Readings.zeta P (x t) i)) (Readings.Gbelow eta P t (x t)
          (i.val + 1))) *
          (P.Nlay i * (-2 * inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1)
            (Readings.zeta P (x t) i)) (Readings.zeta P (x t) i)))) /
        (P.Nlay i * ‖Readings.zeta P (x t) i‖ ^ 2) ^ 2) t := by
  unfold Readings.acoef
  have hz := hasDerivAt_zeta hx ht i (Readings.det_ne_zero_of_zeta_ne_zero P (x t) i hζ)
  have hnum := ((hasDerivAt_perp_comp hz).inner ℝ hG).neg
  have hden := (hasDerivAt_normSq_zeta hx ht i (Readings.det_ne_zero_of_zeta_ne_zero P
    (x t) i hζ)).const_mul (P.Nlay i)
  have hne : P.Nlay i * ‖Readings.zeta P (x t) i‖ ^ 2 ≠ 0 :=
    mul_ne_zero hN (pow_ne_zero 2 (norm_ne_zero_iff.2 hζ))
  have h := hnum.div hden hne
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, real_inner_comm]
  ring

/-- If `a` and `b` are differentiable with positive values, `u*` has derivative
`u* (b'/b - a'/a) / 2`. -/
theorem hasDerivAt_ustar_of {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {x : ℝ → StageState m}
    {t a' b' : ℝ} (i : Fin m)
    (ha : HasDerivAt (fun s ↦ Readings.acoef eta P s (x s) i) a' t)
    (hb : HasDerivAt (fun s ↦ Readings.bcoef P (x s) i) b' t)
    (hapos : 0 < Readings.acoef eta P t (x t) i) (hbpos : 0 < Readings.bcoef P (x t) i) :
    HasDerivAt (fun s ↦ Readings.ustar eta P s (x s) i)
      (Readings.ustar eta P t (x t) i *
        ((b' / Readings.bcoef P (x t) i - a' / Readings.acoef eta P t (x t) i) / 2)) t := by
  unfold Readings.ustar
  exact ODE.hasDerivAt_sqrt_div ha hb hapos hbpos

/-- On `Uopen` with `detLo ≥ 0` every flow map is invertible. -/
theorem det_ne_zero_of_mem_Uopen {m : ℕ} {th : StageField.Thresholds} {P : Planting m}
    {x : StageState m} (hth : 0 ≤ th.detLo) (hx : x ∈ StageField.Uopen th P) (i : Fin m) :
    Mat2.det (x.M i) ≠ 0 :=
  (hth.trans_lt (hx i).1).ne'

/-- On `Uopen` with `lenLo ≥ 0` every covector is nonzero. -/
theorem zeta_ne_zero_of_mem_Uopen {m : ℕ} {th : StageField.Thresholds} {P : Planting m}
    {x : StageState m} (hth : 0 ≤ th.lenLo) (hx : x ∈ StageField.Uopen th P) (i : Fin m) :
    Readings.zeta P x i ≠ 0 :=
  norm_ne_zero_iff.1 (hth.trans_lt (hx i).2.1).ne'

/-- On `Uopen` with `z2Lo ≥ 0` the covectors of the top two layers point upwards. -/
theorem zeta2_pos_of_mem_Uopen {m : ℕ} {th : StageField.Thresholds} {P : Planting m}
    {x : StageState m} (hth : 0 ≤ th.z2Lo) (hx : x ∈ StageField.Uopen th P) (i : Fin m)
    (hi : m ≤ i.val + 2) : 0 < Readings.zeta P x i 1 :=
  hth.trans_lt ((hx i).2.2 hi)

/-- Along a solution, the derivative of `Aamp_i` from those of `|ζ_i|` and `Θ_i`. -/
theorem hasDerivAt_Aamp {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hζ : Readings.zeta P (x t) i ≠ 0) :
    HasDerivAt (fun s ↦ Readings.Aamp P (x s) i)
      (P.Nlay i * (-(inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1)
          (Readings.zeta P (x t) i)) (Readings.zeta P (x t) i)) / ‖Readings.zeta P (x t) i‖) *
          Readings.Pamp (x t) i +
        P.Nlay i * ‖Readings.zeta P (x t) i‖ *
          (-(Readings.acoef eta P t (x t) i * (x t).Omega i))) t := by
  unfold Readings.Aamp
  exact (((hasDerivAt_norm_zeta hx ht i hζ).const_mul (P.Nlay i)).mul (hasDerivAt_Pamp hx ht i))

/-- The ramp of each layer is continuous for a continuous profile. -/
private theorem continuous_ramp {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta) (P : Planting m)
    (i : Fin m) :
    Continuous (fun s ↦ Readings.ramp eta P s i) := by
  unfold Readings.ramp
  exact heta.comp ((continuous_const.mul (continuous_id.sub continuous_const)))

/-- Along a solution the base direction is continuous. -/
private theorem continuousOn_baseDir {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) :
    ContinuousOn (fun s ↦ Readings.baseDir (x s)) (Icc a b) := by
  have h : (fun s ↦ Readings.baseDir (x s)) = fun s ↦ Mat2.unitAt (-(x s).psi) := by
    funext s; exact Readings.baseDir_eq (x s)
  rw [h]
  unfold Mat2.unitAt
  have hψ := continuousOn_psi hx
  exact ((Real.continuous_sin.comp_continuousOn hψ.neg).smul continuousOn_const).add
    ((Real.continuous_cos.comp_continuousOn hψ.neg).smul continuousOn_const)

/-- Along a solution with invertible flow maps below `j`, `Gbelow` is continuous. -/
private theorem continuousOn_Gbelow {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (heta : Continuous eta) (j : ℕ)
    (hdet : ∀ i : Fin m, i.val + 1 < j → ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0) :
    ContinuousOn (fun s ↦ Readings.Gbelow eta P s (x s) j) (Icc a b) := by
  unfold Readings.Gbelow
  refine ((continuousOn_baseDir hx).const_smul P.A0).neg.add ?_
  refine continuousOn_finsetSum _ (fun i _ ↦ ?_)
  by_cases h : i.val + 1 < j
  · simp only [ite_eq_left h]
    exact ((((continuous_ramp heta P i).continuousOn).mul (continuousOn_Theta hx i)).mul
      continuousOn_const).smul (continuousOn_zeta hx i (hdet i h))
  · simp only [ite_eq_right h]
    exact continuousOn_const

/-- Along a solution with invertible flow maps and nonzero covector and frequency, `acoef_i` is
continuous. -/
theorem continuousOn_acoef {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (heta : Continuous eta) (i : Fin m)
    (hdet : ∀ k : Fin m, k ≤ i → ∀ s ∈ Icc a b, Mat2.det ((x s).M k) ≠ 0)
    (hζ : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0) (hN : P.Nlay i ≠ 0) :
    ContinuousOn (fun s ↦ Readings.acoef eta P s (x s) i) (Icc a b) := by
  unfold Readings.acoef
  have hz := continuousOn_zeta hx i (hdet i le_rfl)
  have hG := continuousOn_Gbelow hx heta (i.val + 1)
    (fun k hk ↦ hdet k (by have := Fin.lt_def (a := k) (b := i); rw [Fin.le_def]; omega))
  have hperp : ContinuousOn (fun s ↦ Mat2.perp (Readings.zeta P (x s) i)) (Icc a b) := by
    unfold Mat2.perp
    have h0 := ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn hz
    have h1 := ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn hz
    exact (h1.neg.smul continuousOn_const).add (h0.smul continuousOn_const)
  refine ((hperp.inner hG).neg).div (continuousOn_const.mul (hz.norm.pow 2)) (fun s hs ↦ ?_)
  exact mul_ne_zero hN (pow_ne_zero 2 (norm_ne_zero_iff.2 (hζ s hs)))

/-- Along a solution with invertible flow map, `bcoef_i` is continuous. -/
theorem continuousOn_bcoef {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0) :
    ContinuousOn (fun s ↦ Readings.bcoef P (x s) i) (Icc a b) := by
  unfold Readings.bcoef
  exact continuousOn_const.mul
    (((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn
      (continuousOn_zeta hx i hdet))

/-- Along a solution with nonzero `acoef`, the slope `u*` is continuous. -/
theorem continuousOn_ustar {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (heta : Continuous eta) (i : Fin m)
    (hdet : ∀ k : Fin m, k ≤ i → ∀ s ∈ Icc a b, Mat2.det ((x s).M k) ≠ 0)
    (hζ : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0) (hN : P.Nlay i ≠ 0)
    (ha : ∀ s ∈ Icc a b, Readings.acoef eta P s (x s) i ≠ 0) :
    ContinuousOn (fun s ↦ Readings.ustar eta P s (x s) i) (Icc a b) := by
  unfold Readings.ustar
  exact Real.continuous_sqrt.comp_continuousOn
    ((continuousOn_bcoef hx i (hdet i le_rfl)).div (continuousOn_acoef hx heta i hdet hζ hN) ha)

end Along

namespace Skeleton
namespace StageAux
namespace GrowthReadings

open BoxesGrowth OldStrainState

/-- Along the growth field, `bcoef` of the new layer has derivative `N ζ_1` times the difference of
the feedback rates of the top two layers. -/
theorem hasDerivAt_bcoef_top_growth {m : ℕ} {pr : SteerProfiles} {P : Planting (m + 1)}
    {U : Set (StageState (m + 1))} {a b : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ioo a b) (hζ2 : Readings.zeta P (x t) (Fin.last m) 1 ≠ 0) :
    HasDerivAt (fun s ↦ Readings.bcoef P (x s) (Fin.last m))
      (P.Nlay (Fin.last m) * (Readings.zeta P (x t) (Fin.last m) 1 *
        (Readings.feedbackIdx pr.eta P t (x t) (Fin.last m) -
          Readings.feedbackIdx pr.eta P t (x t) ⟨m - 1, by omega⟩))) t := by
  have h := Along.hasDerivAt_bcoef (u := StageField.growthControl pr P) hx ht (Fin.last m) hζ2
  rw [Along.growthControl_eq_feedbackIdx pr P hm] at h
  exact h

/-- The feedback rate of layer `i` in tilt charts: a sum over the layers below of
`ramp Ω sin (tilt_k) sin θ_{k,i}`, over `cos (tilt_i)`. -/
theorem feedbackIdx_eq_chart {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) (hi2 : 0 < Readings.zeta P y i 1)
    (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P y k 1) :
    Readings.feedbackIdx eta P t y i =
      (∑ k : Fin m, if k < i then
        Readings.ramp eta P t k * y.Omega k * Real.sin (tiltChart P y k) *
          Real.sin (thetaIdx P y k i) else 0) / Real.cos (tiltChart P y i) := by
  have hζ : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hi2; exact lt_irrefl _ hi2
  have hn : 0 < ‖Readings.zeta P y i‖ := norm_pos_iff.2 hζ
  have h2 : Readings.zeta P y i 1 = ‖Readings.zeta P y i‖ * Real.cos (tiltChart P y i) :=
    RecoverG.Readings.zeta_two_eq_norm_mul_cos P y i hi2
  have hcos : 0 < Real.cos (tiltChart P y i) := by nlinarith
  have hzi : Readings.zeta P y i = ‖Readings.zeta P y i‖ • Readings.ehat P y i := by
    change Readings.zeta P y i = ‖Readings.zeta P y i‖ •
      ((1 / ‖Readings.zeta P y i‖) • Readings.zeta P y i)
    rw [smul_smul, mul_one_div_cancel hn.ne', one_smul]
  have hnum : -(∑ k : Fin m, if k < i then
        Readings.ramp eta P t k * y.Omega k * Readings.ehat P y k 0 *
          inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.zeta P y i) else 0) =
      ‖Readings.zeta P y i‖ * ∑ k : Fin m, if k < i then
        Readings.ramp eta P t k * y.Omega k * Real.sin (tiltChart P y k) *
          Real.sin (thetaIdx P y k i) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    split_ifs with hk
    · have hek : Readings.ehat P y k 0 = Real.sin (tiltChart P y k) := by
        rw [ehat_eq_unitAt_tiltChart P y k (hchart k hk), (Mat2.unitAt_coord _).1]
      have hin : inner ℝ (Mat2.perp (Readings.ehat P y k)) (Readings.zeta P y i) =
          -(‖Readings.zeta P y i‖ * Real.sin (thetaIdx P y k i)) := by
        nth_rw 1 [hzi]
        rw [inner_smul_right, inner_perp_ehat_ehat P y k i (hchart k hk) hi2]; ring
      rw [hek, hin]; ring
    · simp
  unfold Readings.feedbackIdx
  rw [hnum, h2]
  field_simp

/-- The difference of the feedback rates of the top two layers in tilt charts. -/
private theorem feedbackIdx_top_sub_prev {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ)
    (y : StageState (m + 1)) (hm : 1 ≤ m)
    (hT2 : 0 < Readings.zeta P y (Fin.last m) 1) (hP2 : 0 < Readings.zeta P y ⟨m - 1, by omega⟩ 1)
    (hchart : ∀ k : Fin (m + 1), k.val < m - 1 → 0 < Readings.zeta P y k 1)
    (hφP : tiltChart P y ⟨m - 1, by omega⟩ = 0) (hΩ : y.Omega ⟨m - 1, by omega⟩ = 0) :
    Readings.feedbackIdx eta P t y (Fin.last m) - Readings.feedbackIdx eta P t y ⟨m - 1, by omega⟩ =
      ∑ k : Fin (m + 1), if k.val < m - 1 then
        Readings.ramp eta P t k * y.Omega k * Real.sin (tiltChart P y k) *
          (Real.sin (thetaIdx P y k (Fin.last m)) / Real.cos (tiltChart P y (Fin.last m)) -
            Real.sin (thetaIdx P y k ⟨m - 1, by omega⟩))
        else 0 := by
  have hcT : ∀ k : Fin (m + 1), k < Fin.last m → 0 < Readings.zeta P y k 1 := by grind
  have hcP : ∀ k : Fin (m + 1), k < (⟨m - 1, by omega⟩ : Fin (m + 1)) → 0 < Readings.zeta P y k 1 :=
    fun k hk ↦ hchart k (Fin.lt_def.1 hk)
  have hpm : m - 1 < m + 1 := by omega
  rw [feedbackIdx_eq_chart eta P t y (Fin.last m) hT2 hcT,
    feedbackIdx_eq_chart eta P t y ⟨m - 1, hpm⟩ hP2 hcP, hφP, Real.cos_zero, div_one,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  by_cases h1 : k.val < m - 1
  · have h2 : k < Fin.last m := Fin.lt_def.2 (by simp; omega)
    have h3 : k < (⟨m - 1, hpm⟩ : Fin (m + 1)) := Fin.lt_def.2 h1
    rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left h1]; ring
  · by_cases h4 : k.val = m - 1
    · have hk : k = ⟨m - 1, hpm⟩ := Fin.ext h4
      have h2 : k < Fin.last m := Fin.lt_def.2 (by simp; omega)
      have h3 : ¬ (k < (⟨m - 1, hpm⟩ : Fin (m + 1))) := fun h ↦ by omega
      rw [ite_eq_left h2, ite_eq_right h3, ite_eq_right h1, hk, hΩ]; simp
    · have h2 : ¬ (k < Fin.last m) := fun h ↦ by have := Fin.lt_def.1 h; simp at this; omega
      have h3 : ¬ (k < (⟨m - 1, hpm⟩ : Fin (m + 1))) := fun h ↦ h1 (Fin.lt_def.1 h)
      rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h1]; simp

/-- One term of the feedback difference is at most `Ωhi Φ (|a - b| + Θ (1 - c0)) / c0`. -/
private theorem feedback_term_bound {w Ω φ a b c c0 Ωhi Φ Θ : ℝ} (hw : 0 ≤ w ∧ w ≤ 1)
    (hΩ : |Ω| ≤ Ωhi)
    (hΦ : |Real.sin φ| ≤ Φ) (hΘ : |b| ≤ Θ) (hc0 : 0 < c0) (hc : c0 ≤ c) (hc1 : c ≤ 1) :
    |w * Ω * Real.sin φ * (Real.sin a / c - Real.sin b)| ≤ Ωhi * Φ * ((|a - b| + Θ *
      (1 - c0)) / c0) := by
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hΩ0 : 0 ≤ Ωhi := (abs_nonneg _).trans hΩ
  have hΦ0 : 0 ≤ Φ := (abs_nonneg _).trans hΦ
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans hΘ
  have hbr : |Real.sin a / c - Real.sin b| ≤ (|a - b| + Θ * (1 - c0)) / c0 := by
    have hsplit : Real.sin a / c - Real.sin b = (Real.sin a - Real.sin b) / c + Real.sin b *
      ((1 - c) / c) := by grind
    rw [hsplit]
    have h1 : |(Real.sin a - Real.sin b) / c| ≤ |a - b| / c0 := by
      rw [abs_div, abs_of_pos hcpos]
      calc |Real.sin a - Real.sin b| / c ≤ |a - b| / c :=
            div_le_div_of_nonneg_right (Real.abs_sin_sub_sin_le a b) hcpos.le
        _ ≤ |a - b| / c0 := div_le_div_of_nonneg_left (abs_nonneg _) hc0 hc
    have hcc : (1 - c) / c ≤ (1 - c0) / c0 := by
      have h := one_div_le_one_div_of_le hc0 hc
      calc (1 - c) / c = 1 / c - 1 := by field_simp
        _ ≤ 1 / c0 - 1 := by linarith
        _ = (1 - c0) / c0 := by field_simp
    have h2 : |Real.sin b * ((1 - c) / c)| ≤ Θ * ((1 - c0) / c0) := by
      rw [abs_mul, abs_div, abs_of_pos hcpos, abs_of_nonneg (show (0 : ℝ) ≤ 1 - c by linarith)]
      have hb : |Real.sin b| ≤ Θ := Real.abs_sin_le_abs.trans hΘ
      exact mul_le_mul hb hcc (div_nonneg (by linarith) hcpos.le) hΘ0
    calc |(Real.sin a - Real.sin b) / c + Real.sin b * ((1 - c) / c)|
        ≤ |a - b| / c0 + Θ * ((1 - c0) / c0) := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (|a - b| + Θ * (1 - c0)) / c0 := by field_simp
  have hwΩ : |w * Ω| ≤ Ωhi := by
    rw [abs_mul, abs_of_nonneg hw.1]
    calc w * |Ω| ≤ 1 * |Ω| := mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _)
      _ ≤ Ωhi := by rw [one_mul]; exact hΩ
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hwΩ hΦ (abs_nonneg _) hΩ0) hbr (abs_nonneg _) (mul_nonneg hΩ0 hΦ0)

/-- Bound on the difference of the feedback rates of the top two layers from bounds on the old
vorticities, tilts and angles. -/
theorem abs_feedbackIdx_top_sub_prev_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ)
    (y : StageState (m + 1)) (hm : 1 ≤ m) {Ωhi Φ Θ : Fin (m + 1) → ℝ} {ϑhi c0 : ℝ}
    (hT2 : 0 < Readings.zeta P y (Fin.last m) 1) (hP2 : 0 < Readings.zeta P y ⟨m - 1, by omega⟩ 1)
    (hchart : ∀ k : Fin (m + 1), k.val < m - 1 → 0 < Readings.zeta P y k 1)
    (hφP : tiltChart P y ⟨m - 1, by omega⟩ = 0) (hΩP : y.Omega ⟨m - 1, by omega⟩ = 0)
    (hc0 : 0 < c0) (hc : c0 ≤ Real.cos (tiltChart P y (Fin.last m)))
    (hw : ∀ k : Fin (m + 1),
      k.val < m - 1 → 0 ≤ Readings.ramp eta P t k ∧ Readings.ramp eta P t k ≤ 1)
    (hΩ : ∀ k : Fin (m + 1), k.val < m - 1 → |y.Omega k| ≤ Ωhi k)
    (hΦ : ∀ k : Fin (m + 1), k.val < m - 1 → |Real.sin (tiltChart P y k)| ≤ Φ k)
    (hΘ : ∀ k : Fin (m + 1), k.val < m - 1 → |thetaIdx P y k ⟨m - 1, by omega⟩| ≤ Θ k)
    (hϑ : ∀ k : Fin (m + 1), k.val < m - 1 →
      |thetaIdx P y k (Fin.last m) - thetaIdx P y k ⟨m - 1, by omega⟩| ≤ ϑhi) :
    |Readings.feedbackIdx eta P t y (Fin.last m) - Readings.feedbackIdx eta P t y ⟨m - 1,
      by omega⟩| ≤
      ∑ k : Fin (m + 1), if k.val < m - 1 then Ωhi k * Φ k * ((ϑhi + Θ k * (1 - c0)) / c0) else 0
        := by
  rw [feedbackIdx_top_sub_prev eta P t y hm hT2 hP2 hchart hφP hΩP]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ ↦ ?_))
  split_ifs with h
  · refine (feedback_term_bound (hw k h) (hΩ k h) (hΦ k h) (hΘ k h) hc0 hc
    (Real.cos_le_one _)).trans ?_
    have hΩ0 : 0 ≤ Ωhi k := (abs_nonneg _).trans (hΩ k h)
    have hΦ0 : 0 ≤ Φ k := (abs_nonneg _).trans (hΦ k h)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΩ0 hΦ0)
    apply div_le_div_of_nonneg_right _ hc0.le
    have := hϑ k h
    nlinarith [Real.cos_le_one (tiltChart P y (Fin.last m))]
  · simp

/-- `|N ζ_1 Δ| ≤ (Δhi / s0) bcoef` when `|Δ| ≤ Δhi` and `sin (tilt) ≥ s0`. -/
theorem abs_bcoef_rate_le {m : ℕ} (P : Planting (m + 1)) (y : StageState (m + 1)) {Δ Δhi s0 : ℝ}
    (hN : 0 ≤ P.Nlay (Fin.last m)) (hT2 : 0 < Readings.zeta P y (Fin.last m) 1) (hs0 : 0 < s0)
    (hsin : s0 ≤ Real.sin (tiltChart P y (Fin.last m))) (hΔ : |Δ| ≤ Δhi) :
    |P.Nlay (Fin.last m) * (Readings.zeta P y (Fin.last m) 1 * Δ)| ≤
      Δhi / s0 * Readings.bcoef P y (Fin.last m) := by
  have hζ : Readings.zeta P y (Fin.last m) ≠ 0 := fun h ↦ by rw [h] at hT2; exact lt_irrefl _ hT2
  have hn : 0 < ‖Readings.zeta P y (Fin.last m)‖ := norm_pos_iff.2 hζ
  have h2 : Readings.zeta P y (Fin.last m) 1 =
      ‖Readings.zeta P y (Fin.last m)‖ * Real.cos (tiltChart P y (Fin.last m)) :=
    RecoverG.Readings.zeta_two_eq_norm_mul_cos P y (Fin.last m) hT2
  have h1 : Readings.bcoef P y (Fin.last m) = P.Nlay (Fin.last m) *
      (‖Readings.zeta P y (Fin.last m)‖ * Real.sin (tiltChart P y (Fin.last m))) := by
    unfold Readings.bcoef
    rw [RecoverG.Readings.zeta_one_eq_norm_mul_sin P y (Fin.last m) hζ]; rfl
  have hcos1 : Real.cos (tiltChart P y (Fin.last m)) ≤ 1 := Real.cos_le_one _
  have hcos0 : 0 ≤ Real.cos (tiltChart P y (Fin.last m)) := by nlinarith
  have hΔ0 : 0 ≤ Δhi := (abs_nonneg _).trans hΔ
  rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg hN, abs_of_nonneg (mul_nonneg hn.le hcos0)]
  have hkey : Real.cos (tiltChart P y (Fin.last m)) * |Δ| ≤
      Δhi / s0 * Real.sin (tiltChart P y (Fin.last m)) := by
    calc Real.cos (tiltChart P y (Fin.last m)) * |Δ| ≤ 1 * Δhi :=
          mul_le_mul hcos1 hΔ (abs_nonneg _) zero_le_one
      _ = Δhi / s0 * s0 := by field_simp
      _ ≤ Δhi / s0 * Real.sin (tiltChart P y (Fin.last m)) :=
          mul_le_mul_of_nonneg_left hsin (div_nonneg hΔ0 hs0.le)
  calc P.Nlay (Fin.last m) * (‖Readings.zeta P y (Fin.last m)‖ * Real.cos (tiltChart P y
    (Fin.last m)) * |Δ|)
      = P.Nlay (Fin.last m) * ‖Readings.zeta P y (Fin.last m)‖ *
          (Real.cos (tiltChart P y (Fin.last m)) * |Δ|) := by ring
    _ ≤ P.Nlay (Fin.last m) * ‖Readings.zeta P y (Fin.last m)‖ *
          (Δhi / s0 * Real.sin (tiltChart P y (Fin.last m))) :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg hN hn.le)
    _ = Δhi / s0 * (P.Nlay (Fin.last m) *
          (‖Readings.zeta P y (Fin.last m)‖ * Real.sin (tiltChart P y (Fin.last m)))) := by ring

/-- If `|a'| ≤ ra a`, `|b'| ≤ rb b` and `ra + rb ≤ 2 μ L ≤ 2 μ au`, then
`|(b'/b - a'/a) / 2| ≤ μ au`. -/
theorem abs_ell_le {a a' b b' ra rb μ L au : ℝ} (ha : 0 < a) (hb : 0 < b) (hra : |a'| ≤ ra * a)
    (hrb : |b'| ≤ rb * b) (hμ : ra + rb ≤ 2 * μ * L) (hL : L ≤ au) (hμ0 : 0 ≤ μ) :
    |(b' / b - a' / a) / 2| ≤ μ * au := by
  have h1 : |b' / b| ≤ rb := by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact hrb
  have h2 : |a' / a| ≤ ra := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact hra
  have h3 : |b' / b - a' / a| ≤ rb + ra := (abs_sub _ _).trans (add_le_add h1 h2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have : μ * L ≤ μ * au := mul_le_mul_of_nonneg_left hL hμ0
  linarith

/-- Along a solution with upward covectors, the derivative of `calGState` of layer `i`. -/
theorem hasDerivAt_calGState {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hi2 : 0 < Readings.zeta P (x t) i 1) (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P
      (x t) k 1)
    {A' w' : Fin m → ℝ}
    (hA : ∀ k : Fin m, k < i → HasDerivAt (fun s ↦ Readings.Aamp P (x s) k) (A' k) t)
    (hw : ∀ k : Fin m, k < i → HasDerivAt (fun s ↦ Readings.ramp eta P s k) (w' k) t) :
    HasDerivAt (fun s ↦ calGState eta P s (x s) i)
      (-(P.A0 * Real.cos (Real.arcsin (Readings.ehat P (x t) i 0) + (x t).psi) *
          Readings.SigmaIdx eta P t (x t) i) +
        ∑ k : Fin m, if k < i then
          w' k * Readings.Aamp P (x t) k *
              Real.sin (Real.arcsin (Readings.ehat P (x t) i 0) - Real.arcsin (Readings.ehat P
                (x t) k 0)) +
            Readings.ramp eta P t k * A' k *
              Real.sin (Real.arcsin (Readings.ehat P (x t) i 0) - Real.arcsin (Readings.ehat P
                (x t) k 0)) +
            Readings.ramp eta P t k * Readings.Aamp P (x t) k *
              Real.cos (Real.arcsin (Readings.ehat P (x t) i 0) - Real.arcsin (Readings.ehat P
                (x t) k 0)) *
              (Readings.SigmaIdx eta P t (x t) k - Readings.SigmaIdx eta P t (x t) i)
        else 0) t := by
  have hφi := Along.hasDerivAt_tilt hx ht i hi2
  have hψ := Along.hasDerivAt_psi hx ht
  have hbase : HasDerivAt (fun s ↦ P.A0 * Real.sin (Real.arcsin (Readings.ehat P (x s) i 0) +
    (x s).psi))
      (-(P.A0 * Real.cos (Real.arcsin (Readings.ehat P (x t) i 0) + (x t).psi) *
        Readings.SigmaIdx eta P t (x t) i)) t := by
    have h := ((hφi.add hψ).sin).const_mul P.A0
    refine h.congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hterm : ∀ k : Fin m, HasDerivAt (fun s ↦ if k < i then
        Readings.ramp eta P s k * Readings.Aamp P (x s) k *
          Real.sin (Real.arcsin (Readings.ehat P (x s) i 0) - Real.arcsin (Readings.ehat P
            (x s) k 0))
        else 0)
      (if k < i then
          w' k * Readings.Aamp P (x t) k *
              Real.sin (Real.arcsin (Readings.ehat P (x t) i 0) - Real.arcsin (Readings.ehat P
                (x t) k 0)) +
            Readings.ramp eta P t k * A' k *
              Real.sin (Real.arcsin (Readings.ehat P (x t) i 0) - Real.arcsin (Readings.ehat P
                (x t) k 0)) +
            Readings.ramp eta P t k * Readings.Aamp P (x t) k *
              Real.cos (Real.arcsin (Readings.ehat P (x t) i 0) - Real.arcsin (Readings.ehat P
                (x t) k 0)) *
              (Readings.SigmaIdx eta P t (x t) k - Readings.SigmaIdx eta P t (x t) i)
        else 0) t := by
    intro k
    by_cases hk : k < i
    · simp only [ite_eq_left hk]
      have hθ := (hφi.sub (Along.hasDerivAt_tilt hx ht k (hchart k hk))).sin
      have h := ((hw k hk).mul (hA k hk)).mul hθ
      refine h.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.sub_apply]
      ring
    · simp only [ite_eq_right hk]
      exact hasDerivAt_const _ _
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun k _ ↦ hterm k)
  unfold calGState
  have h := hbase.add hsum
  refine h.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · exact Filter.Eventually.of_forall (fun s ↦ by simp only [Pi.add_apply, Finset.sum_apply])
  · rfl

/-- Near a time where the covectors point upwards, `acoef = calGState / (N |ζ|)`. -/
private theorem acoef_eventuallyEq_calGState {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hdet : ∀ k : Fin m, k ≤ i → ∀ s ∈ Icc a b, Mat2.det ((x s).M k) ≠ 0)
    (hi2 : 0 < Readings.zeta P (x t) i 1) (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P
      (x t) k 1) :
    ∀ᶠ s in nhds t, Readings.acoef eta P s (x s) i =
      calGState eta P s (x s) i / (P.Nlay i * ‖Readings.zeta P (x s) i‖) := by
  have hIcc : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hpos : ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P (x t) k 1 →
      ∀ᶠ s in nhds t, 0 < Readings.zeta P (x s) k 1 := by
    intro k hk hk2
    have hc : ContinuousOn (fun s ↦ Readings.zeta P (x s) k 1) (Icc a b) :=
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn
        (Along.continuousOn_zeta hx k (hdet k hk))
    have hca : ContinuousAt (fun s ↦ Readings.zeta P (x s) k 1) t := hc.continuousAt hIcc
    exact hca.preimage_mem_nhds (Ioi_mem_nhds hk2)
  have hall : ∀ᶠ s in nhds t, 0 < Readings.zeta P (x s) i 1 ∧
      ∀ k : Fin m, k < i → 0 < Readings.zeta P (x s) k 1 := by
    refine (hpos i le_rfl hi2).and ?_
    have : ∀ k ∈ (Finset.univ.filter (fun k : Fin m ↦ k < i)), ∀ᶠ s in nhds t,
        0 < Readings.zeta P (x s) k 1 := fun k hk ↦ by grind
    have h := (Finset.eventually_all (Finset.univ.filter (fun k : Fin m ↦ k < i))).2 this
    refine h.mono (fun s hs k hk ↦ hs k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩))
  exact hall.mono (fun s hs ↦ acoef_eq_calGState_div eta P s (x s) i hs.1 hs.2)

/-- The derivative of `acoef_i` through `calGState` and the logarithmic derivative of `|ζ_i|`. -/
theorem hasDerivAt_acoef_via_calG {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hdet : ∀ k : Fin m, k ≤ i → ∀ s ∈ Icc a b, Mat2.det ((x s).M k) ≠ 0)
    (hi2 : 0 < Readings.zeta P (x t) i 1) (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P
      (x t) k 1)
    (hN : P.Nlay i ≠ 0) {G' : ℝ} (hG : HasDerivAt (fun s ↦ calGState eta P s (x s) i) G' t) :
    HasDerivAt (fun s ↦ Readings.acoef eta P s (x s) i)
      ((G' * (P.Nlay i * ‖Readings.zeta P (x t) i‖) -
          calGState eta P t (x t) i * (P.Nlay i *
            (-(inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1)
              (Readings.zeta P (x t) i)) (Readings.zeta P (x t) i)) / ‖Readings.zeta P (x t) i‖))) /
        (P.Nlay i * ‖Readings.zeta P (x t) i‖) ^ 2) t := by
  have hζ : Readings.zeta P (x t) i ≠ 0 := fun h ↦ by rw [h] at hi2; exact lt_irrefl _ hi2
  have hn := Along.hasDerivAt_norm_zeta hx ht i hζ
  have hden := hn.const_mul (P.Nlay i)
  have hq := hG.div hden (mul_ne_zero hN (norm_ne_zero_iff.2 hζ))
  exact (hq.congr_of_eventuallyEq ((acoef_eventuallyEq_calGState hx ht i hdet hi2 hchart).mono
    (fun s hs ↦ hs))).congr_deriv rfl

/-- The logarithmic derivative of `|ζ_i|` is minus the strain sum over the layers below. -/
theorem norm_logDeriv_eq_rhoSum {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hζ : Readings.zeta P (x t) i ≠ 0) :
    -(inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1) (Readings.zeta P (x t) i))
        (Readings.zeta P (x t) i)) / ‖Readings.zeta P (x t) i‖ / ‖Readings.zeta P (x t) i‖ =
      -(∑ k : Fin m, if k < i then
        Readings.ramp eta P t k * (x t).Omega k *
          (inner ℝ (Readings.ehat P (x t) k) (Readings.ehat P (x t) i) *
            inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t) i))
        else 0) := by
  have hn : ‖Readings.zeta P (x t) i‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  have h1 := (Along.hasDerivAt_norm_zeta hx ht i hζ).log hn
  have h2 := Along.hasDerivAt_rho_ehat hx ht i hζ
  have h3 : HasDerivAt (fun s ↦ Readings.rho P (x s) i)
      (-(inner ℝ (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1) (Readings.zeta P (x t) i))
        (Readings.zeta P (x t) i)) / ‖Readings.zeta P (x t) i‖ / ‖Readings.zeta P (x t) i‖) t := by
    unfold Readings.rho; exact h1
  exact h3.unique h2

/-- If `|G'| ≤ Ghi`, `calGState ≥ Glo` and the logarithmic rate of `|ζ|` is at most `ρhi`, then the
derivative of `acoef` is at most `(Ghi / Glo + ρhi) acoef`. -/
theorem abs_acoef_deriv_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) {G' n' Ghi Glo ρhi : ℝ} (hN : 0 < P.Nlay i) (hζ : Readings.zeta P y i ≠ 0)
    (ha : Readings.acoef eta P t y i = calGState eta P t y i / (P.Nlay i * ‖Readings.zeta P y i‖))
    (hGlo : 0 < Glo) (hG : Glo ≤ calGState eta P t y i) (hG' : |G'| ≤ Ghi)
    (hρ : |n' / ‖Readings.zeta P y i‖| ≤ ρhi) :
    |(G' * (P.Nlay i * ‖Readings.zeta P y i‖) - calGState eta P t y i * (P.Nlay i * n')) /
        (P.Nlay i * ‖Readings.zeta P y i‖) ^ 2| ≤
      (Ghi / Glo + ρhi) * Readings.acoef eta P t y i := by
  have hn : 0 < ‖Readings.zeta P y i‖ := norm_pos_iff.2 hζ
  have hNn : 0 < P.Nlay i * ‖Readings.zeta P y i‖ := mul_pos hN hn
  have hGpos : 0 < calGState eta P t y i := lt_of_lt_of_le hGlo hG
  have hapos : 0 < Readings.acoef eta P t y i := by rw [ha]; exact div_pos hGpos hNn
  have hval : (G' * (P.Nlay i * ‖Readings.zeta P y i‖) - calGState eta P t y i * (P.Nlay i * n')) /
      (P.Nlay i * ‖Readings.zeta P y i‖) ^ 2 =
      Readings.acoef eta P t y i * (G' / calGState eta P t y i - n' / ‖Readings.zeta P y i‖) := by
    grind
  rw [hval, abs_mul, abs_of_pos hapos, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hapos.le
  refine (abs_sub _ _).trans (add_le_add ?_ hρ)
  rw [abs_div, abs_of_pos hGpos]
  calc |G'| / calGState eta P t y i ≤ Ghi / calGState eta P t y i :=
        div_le_div_of_nonneg_right hG' hGpos.le
    _ ≤ Ghi / Glo := div_le_div_of_nonneg_left ((abs_nonneg _).trans hG') hGlo hG

/-- Bound on the derivative of `calGState` from caps on the amplitudes, ramp rates, angles and
strain differences of the layers below. -/
theorem abs_calGState_deriv_le' {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) {A' w' ω α Acap Θc Dcap : Fin m → ℝ} {Si : ℝ}
    (hSi : |Readings.SigmaIdx eta P t y i| ≤ Si)
    (hD : ∀ k : Fin m,
      k < i → |Readings.SigmaIdx eta P t y k - Readings.SigmaIdx eta P t y i| ≤ Dcap k)
    (hΘ : ∀ k : Fin m, k < i →
      |Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y k 0))| ≤ Θc k)
    (hA : ∀ k : Fin m, k < i → 0 ≤ Readings.Aamp P y k ∧ Readings.Aamp P y k ≤ Acap k)
    (hα : ∀ k : Fin m, k < i → 0 ≤ α k)
    (hA' : ∀ k : Fin m, k < i → |A' k| ≤ α k * Readings.Aamp P y k)
    (hw : ∀ k : Fin m, k < i → 0 ≤ Readings.ramp eta P t k ∧ Readings.ramp eta P t k ≤ 1)
    (hw' : ∀ k : Fin m, k < i → |w' k| ≤ ω k) :
    |-(P.A0 * Real.cos (Real.arcsin
      (Readings.ehat P y i 0) + y.psi) * Readings.SigmaIdx eta P t y i) +
        ∑ k : Fin m, if k < i then
          w' k * Readings.Aamp P y k *
              Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y k 0)) +
            Readings.ramp eta P t k * A' k *
              Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y k 0)) +
            Readings.ramp eta P t k * Readings.Aamp P y k *
              Real.cos (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y k 0)) *
              (Readings.SigmaIdx eta P t y k - Readings.SigmaIdx eta P t y i)
        else 0| ≤
      |P.A0| * Si + ∑ k : Fin m, if k < i then Acap k * (ω k * Θc k + α k * Θc k + Dcap k) else 0
        := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul, abs_mul]
    have hc := Real.abs_cos_le_one (Real.arcsin (Readings.ehat P y i 0) + y.psi)
    have h0 : 0 ≤ |P.A0| := abs_nonneg _
    calc |P.A0| * |Real.cos (Real.arcsin (Readings.ehat P y i 0) + y.psi)| *
          |Readings.SigmaIdx eta P t y i|
        ≤ |P.A0| * 1 * Si := mul_le_mul (mul_le_mul_of_nonneg_left hc h0) hSi (abs_nonneg _)
            (by positivity)
      _ = |P.A0| * Si := by ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ ↦ ?_))
    split_ifs with hk
    · obtain ⟨hA0, hAc⟩ := hA k hk
      obtain ⟨hw0, hw1⟩ := hw k hk
      set θ := Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y k 0)
      have hs1 := hΘ k hk
      have hc1 := Real.abs_cos_le_one θ
      have hω0 : 0 ≤ ω k := (abs_nonneg _).trans (hw' k hk)
      have hdS := hD k hk
      have h1 : |w' k * Readings.Aamp P y k * Real.sin θ| ≤ Acap k * (ω k * Θc k) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA0]
        calc |w' k| * Readings.Aamp P y k * |Real.sin θ| ≤ ω k * Acap k * Θc k :=
            mul_le_mul (mul_le_mul (hw' k hk) hAc hA0 hω0) hs1 (abs_nonneg _)
              (mul_nonneg hω0 (hA0.trans hAc))
          _ = Acap k * (ω k * Θc k) := by ring
      have h2 : |Readings.ramp eta P t k * A' k * Real.sin θ| ≤ Acap k * (α k * Θc k) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0]
        calc Readings.ramp eta P t k * |A' k| * |Real.sin θ| ≤ 1 * (α k * Acap k) * Θc k :=
            mul_le_mul (mul_le_mul hw1 ((hA' k hk).trans (mul_le_mul_of_nonneg_left hAc (hα k hk)))
              (abs_nonneg _) zero_le_one) hs1 (abs_nonneg _) (by nlinarith [hα k hk, hA0.trans hAc])
          _ = Acap k * (α k * Θc k) := by ring
      have h3 : |Readings.ramp eta P t k * Readings.Aamp P y k * Real.cos θ *
          (Readings.SigmaIdx eta P t y k - Readings.SigmaIdx eta P t y i)| ≤ Acap k * Dcap k := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hA0]
        calc Readings.ramp eta P t k * Readings.Aamp P y k * |Real.cos θ| *
              |Readings.SigmaIdx eta P t y k - Readings.SigmaIdx eta P t y i|
            ≤ 1 * Acap k * 1 * Dcap k :=
              mul_le_mul (mul_le_mul (mul_le_mul hw1 hAc hA0 zero_le_one) hc1 (abs_nonneg _)
                (by nlinarith [hA0.trans hAc])) hdS (abs_nonneg _) (by nlinarith [hA0.trans hAc])
          _ = Acap k * Dcap k := by ring
      calc |w' k * Readings.Aamp P y k * Real.sin θ + Readings.ramp eta P t k * A' k * Real.sin θ +
            Readings.ramp eta P t k * Readings.Aamp P y k * Real.cos θ *
              (Readings.SigmaIdx eta P t y k - Readings.SigmaIdx eta P t y i)|
          ≤ Acap k * (ω k * Θc k) + Acap k * (α k * Θc k) + Acap k * Dcap k :=
            (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
        _ = Acap k * (ω k * Θc k + α k * Θc k + Dcap k) := by ring
    · simp

end GrowthReadings
end StageAux
end Skeleton

end AffineCore
