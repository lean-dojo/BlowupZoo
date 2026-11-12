/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Linear
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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

/-!
# The angle of the first stage during the steer

In the first stage the steer prescribes the horizontal covector `Z = sin (s - psi)`, and the control
moves `psi` at the rate `-Z' / cos (s - psi)`. `sin_sub_eq_of_control` shows that this keeps
`sin (s - psi) = Z` along the steer, and `steer_window` reads off `psi = s - arcsin Z` with
`|s - psi| ≤ arcsin c` and `cos (s - psi) ≥ sqrt (1 - c^2)` when `|Z| ≤ c`.
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Arcsin

/-- If `psi' = -(Z' / cos (s - psi))` with `cos (s - psi) ≠ 0` and the identity holds at the start,
then `sin (s - psi) = Z` throughout. -/
theorem sin_sub_eq_of_control {ψ Z Z' : ℝ → ℝ} {s t₀ t₁ : ℝ}
    (hψc : ContinuousOn ψ (Icc t₀ t₁)) (hZc : ContinuousOn Z (Icc t₀ t₁))
    (hZ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt Z (Z' t) t)
    (hcos : ∀ t ∈ Ioo t₀ t₁, Real.cos (s - ψ t) ≠ 0)
    (hψ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt ψ (-(Z' t / Real.cos (s - ψ t))) t)
    (h0 : Real.sin (s - ψ t₀) = Z t₀) :
    ∀ t ∈ Icc t₀ t₁, Real.sin (s - ψ t) = Z t := by
  have key := ODE.eq_of_hasDerivAt_zero (f := fun t ↦ Real.sin (s - ψ t) - Z t) (a := t₀) (b := t₁)
    ((Real.continuous_sin.comp_continuousOn (continuousOn_const.sub hψc)).sub hZc) ?_
  · intro t ht
    have := key t ht
    simp only [h0, sub_self] at this
    linarith
  · intro t ht
    have hd := (((hasDerivAt_const t s).sub (hψ t ht)).sin).sub (hZ t ht)
    refine hd.congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp [hcos t ht]
    ring

/-- The same with the derivative written `-Z' / cos (s - psi)`. -/
theorem sin_sub_eq_of_control' {ψ Z Z' : ℝ → ℝ} {s t₀ t₁ : ℝ}
    (hψc : ContinuousOn ψ (Icc t₀ t₁)) (hZc : ContinuousOn Z (Icc t₀ t₁))
    (hZ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt Z (Z' t) t)
    (hcos : ∀ t ∈ Ioo t₀ t₁, Real.cos (s - ψ t) ≠ 0)
    (hψ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt ψ (-(Z' t) / Real.cos (s - ψ t)) t)
    (h0 : Real.sin (s - ψ t₀) = Z t₀) :
    ∀ t ∈ Icc t₀ t₁, Real.sin (s - ψ t) = Z t :=
  sin_sub_eq_of_control hψc hZc hZ hcos (fun t ht ↦ by rw [← neg_div]; exact hψ t ht) h0

/-- If `sin (s - ψ) = Z` and `|s - ψ| ≤ π/2`, then `ψ = s - arcsin Z`. -/
theorem eq_sub_arcsin_of_sin_sub_eq {ψ Z s : ℝ} (hsin : Real.sin (s - ψ) = Z)
    (hb : |s - ψ| ≤ Real.pi / 2) : ψ = s - Real.arcsin Z := by
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  have := Real.arcsin_sin hl hr
  rw [hsin] at this
  linarith

/-- If moreover `|Z| ≤ c`, then `|s - ψ| ≤ arcsin c`. -/
private theorem abs_sub_le_arcsin {ψ Z s c : ℝ} (hsin : Real.sin (s - ψ) = Z)
    (hb : |s - ψ| ≤ Real.pi / 2) (hZ : |Z| ≤ c) : |s - ψ| ≤ Real.arcsin c := by
  have hψ := eq_sub_arcsin_of_sin_sub_eq hsin hb
  have h1 : s - ψ = Real.arcsin Z := by linarith
  obtain ⟨hl, hr⟩ := abs_le.mp hZ
  rw [h1, abs_le]
  constructor
  · rw [← Real.arcsin_neg]
    exact Real.arcsin_le_arcsin hl
  · exact Real.arcsin_le_arcsin hr

/-- Under the same hypotheses, `cos (s - ψ) = sqrt (1 - Z^2) ≥ sqrt (1 - c^2)`. -/
theorem sqrt_le_cos_sub {ψ Z s c : ℝ} (hsin : Real.sin (s - ψ) = Z)
    (hb : |s - ψ| ≤ Real.pi / 2) (hZ : |Z| ≤ c) :
    Real.cos (s - ψ) = Real.sqrt (1 - Z ^ 2) ∧ Real.sqrt (1 - c ^ 2) ≤ Real.cos (s - ψ) := by
  have hψ := eq_sub_arcsin_of_sin_sub_eq hsin hb
  have h1 : s - ψ = Real.arcsin Z := by linarith
  have hcos : Real.cos (s - ψ) = Real.sqrt (1 - Z ^ 2) := by rw [h1, Real.cos_arcsin]
  refine ⟨hcos, ?_⟩
  rw [hcos]
  apply Real.sqrt_le_sqrt
  have : Z ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs Z]
    exact pow_le_pow_left₀ (abs_nonneg Z) hZ 2
  linarith

/-- If `Z ≤ sin s` with `|s| ≤ π/2`, then `ψ ≥ 0`. -/
private theorem psi_nonneg_of_le_sin {ψ Z s : ℝ} (hsin : Real.sin (s - ψ) = Z)
    (hb : |s - ψ| ≤ Real.pi / 2) (hs : |s| ≤ Real.pi / 2) (hZ : Z ≤ Real.sin s) : 0 ≤ ψ := by
  have hψ := eq_sub_arcsin_of_sin_sub_eq hsin hb
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  have := Real.arcsin_le_arcsin hZ
  rw [Real.arcsin_sin hl hr] at this
  linarith

/-- `ψ ∈ [s - arcsin c, s + arcsin c]`. -/
private theorem psi_mem_Icc {ψ Z s c : ℝ} (hsin : Real.sin (s - ψ) = Z)
    (hb : |s - ψ| ≤ Real.pi / 2) (hZ : |Z| ≤ c) :
    ψ ∈ Icc (s - Real.arcsin c) (s + Real.arcsin c) := by
  obtain ⟨hl, hr⟩ := abs_le.mp (abs_sub_le_arcsin hsin hb hZ)
  exact ⟨by linarith, by linarith⟩

/-- `cos (s - ψ) > 0` when `|s - ψ| ≤ A < π/2`. -/
theorem cos_sub_pos {ψ s A : ℝ} (hA : A < Real.pi / 2) (hb : |s - ψ| ≤ A) :
    0 < Real.cos (s - ψ) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- Along the steer of the first stage, inside the branch `|s - ψ| ≤ A < π/2` and with `|Z| ≤ c`:
`sin (s - ψ) = Z`, `ψ = s - arcsin Z`, `|s - ψ| ≤ arcsin c` and `cos (s - ψ) ≥ sqrt (1 - c^2)`. -/
private theorem steer_window {ψ Z Z' : ℝ → ℝ} {s t₀ t₁ A c : ℝ}
    (hψc : ContinuousOn ψ (Icc t₀ t₁)) (hZc : ContinuousOn Z (Icc t₀ t₁))
    (hZ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt Z (Z' t) t)
    (hψ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt ψ (-(Z' t / Real.cos (s - ψ t))) t)
    (h0 : Real.sin (s - ψ t₀) = Z t₀)
    (hA : A < Real.pi / 2) (hbranch : ∀ t ∈ Icc t₀ t₁, |s - ψ t| ≤ A)
    (hZb : ∀ t ∈ Icc t₀ t₁, |Z t| ≤ c) :
    ∀ t ∈ Icc t₀ t₁, Real.sin (s - ψ t) = Z t ∧ ψ t = s - Real.arcsin (Z t) ∧
      |s - ψ t| ≤ Real.arcsin c ∧ Real.sqrt (1 - c ^ 2) ≤ Real.cos (s - ψ t) := by
  have hcos : ∀ t ∈ Ioo t₀ t₁, Real.cos (s - ψ t) ≠ 0 :=
    fun t ht ↦ (cos_sub_pos hA (hbranch t (Ioo_subset_Icc_self ht))).ne'
  intro t ht
  have hsin := sin_sub_eq_of_control hψc hZc hZ hcos hψ h0 t ht
  have hb : |s - ψ t| ≤ Real.pi / 2 := (hbranch t ht).trans hA.le
  exact ⟨hsin, eq_sub_arcsin_of_sin_sub_eq hsin hb, abs_sub_le_arcsin hsin hb (hZb t ht),
    (sqrt_le_cos_sub hsin hb (hZb t ht)).2⟩

/-- The same window with `Z ≤ sin s`, which adds `0 ≤ ψ ≤ s + arcsin c`. -/
theorem steer_window_nonneg {ψ Z Z' : ℝ → ℝ} {s t₀ t₁ A c : ℝ}
    (hψc : ContinuousOn ψ (Icc t₀ t₁)) (hZc : ContinuousOn Z (Icc t₀ t₁))
    (hZ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt Z (Z' t) t)
    (hψ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt ψ (-(Z' t / Real.cos (s - ψ t))) t)
    (h0 : Real.sin (s - ψ t₀) = Z t₀)
    (hA : A < Real.pi / 2) (hbranch : ∀ t ∈ Icc t₀ t₁, |s - ψ t| ≤ A)
    (hZb : ∀ t ∈ Icc t₀ t₁, |Z t| ≤ c) (hs : |s| ≤ Real.pi / 2)
    (hZle : ∀ t ∈ Icc t₀ t₁, Z t ≤ Real.sin s) :
    ∀ t ∈ Icc t₀ t₁, Real.sin (s - ψ t) = Z t ∧ ψ t = s - Real.arcsin (Z t) ∧
      |s - ψ t| ≤ Real.arcsin c ∧ Real.sqrt (1 - c ^ 2) ≤ Real.cos (s - ψ t) ∧
      0 ≤ ψ t ∧ ψ t ≤ s + Real.arcsin c := by
  intro t ht
  obtain ⟨hsin, hψt, habs, hcos⟩ := steer_window hψc hZc hZ hψ h0 hA hbranch hZb t ht
  have hb : |s - ψ t| ≤ Real.pi / 2 := (hbranch t ht).trans hA.le
  exact ⟨hsin, hψt, habs, hcos, psi_nonneg_of_le_sin hsin hb hs (hZle t ht),
    (psi_mem_Icc hsin hb (hZb t ht)).2⟩

/-- `sqrt (1 - (1/4)^2) = sqrt 15 / 4`. -/
private theorem sqrt_one_sub_quarter_sq :
    Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) = Real.sqrt 15 / 4 := by norm_num

/-- `arcsin c ≤ 6c/5` for `0 ≤ c ≤ 1/4`. -/
theorem arcsin_le_six_fifths_mul {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 4) :
    Real.arcsin c ≤ 6 / 5 * c := by
  have h1 : Real.arcsin c ≤ Real.tan (Real.arcsin c) := by
    apply Real.le_tan
    · exact Real.arcsin_nonneg.mpr hc0
    · have : Real.arcsin c ≤ Real.arcsin (1 / 4) := Real.arcsin_le_arcsin hc
      have h2 : Real.arcsin (1 / 4 : ℝ) < Real.pi / 2 := by
        rw [Real.arcsin_lt_pi_div_two]; norm_num
      linarith
  rw [Real.tan_arcsin] at h1
  have hs : Real.sqrt 15 / 4 ≤ Real.sqrt (1 - c ^ 2) := by
    rw [← sqrt_one_sub_quarter_sq]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h15 : (7 / 2 : ℝ) < Real.sqrt 15 := by
    rw [show (7 / 2 : ℝ) = Real.sqrt (49 / 4) by
      rw [show (49 / 4 : ℝ) = (7 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  calc Real.arcsin c ≤ c / Real.sqrt (1 - c ^ 2) := h1
    _ ≤ c / (Real.sqrt 15 / 4) := div_le_div_of_nonneg_left hc0 (by positivity) hs
    _ = 4 * c / Real.sqrt 15 := by ring
    _ ≤ 6 / 5 * c := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith

end Stage1Arcsin
end StageAux
end Skeleton
end AffineCore
