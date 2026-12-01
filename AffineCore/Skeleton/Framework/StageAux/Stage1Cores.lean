/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1
import AffineCore.Skeleton.Framework.StageAux.Stage1Arcsin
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
# The core of Proposition 4.8

`steerArcsinStatement` proves the core statement of Proposition 4.8 about the steer of the first
stage, using that the angle `s - psi` cannot cross `±π/2` while its cosine stays nonzero
(`abs_sub_le_of_cos_ne_zero`) and the bound `arcsin c ≤ c / sqrt (1 - c^2)`.
-/

public section

noncomputable section

open Real Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Cores

open Stage1Arcsin

/-- `arcsin c ≤ c / sqrt (1 - c^2)` for `0 ≤ c < 1`. -/
private theorem arcsin_le_div_sqrt {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Real.arcsin c ≤ c / Real.sqrt (1 - c ^ 2) := by
  have h1 : Real.arcsin c ≤ Real.tan (Real.arcsin c) := by
    apply Real.le_tan
    · exact Real.arcsin_nonneg.mpr hc0
    · exact Real.arcsin_lt_pi_div_two.mpr hc1
  rwa [Real.tan_arcsin] at h1

/-- If `|s - ψ|` starts below `π/2` and `cos (s - ψ)` never vanishes inside, then `|s - ψ| ≤ π/2`
throughout. -/
private theorem abs_sub_le_of_cos_ne_zero {ψ : ℝ → ℝ} {s t₁ t₂ : ℝ}
    (hψc : ContinuousOn ψ (Icc t₁ t₂))
    (h0 : |s - ψ t₁| < π / 2) (hcos : ∀ t ∈ Ioo t₁ t₂, Real.cos (s - ψ t) ≠ 0) :
    ∀ t ∈ Icc t₁ t₂, |s - ψ t| ≤ π / 2 := by
  intro t ht
  by_contra hgt
  rw [not_le] at hgt
  have hfc : ContinuousOn (fun r ↦ s - ψ r) (Icc t₁ t) :=
    (continuousOn_const.sub hψc).mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨h0l, h0r⟩ := abs_lt.mp h0
  rcases le_or_gt 0 (s - ψ t) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hgt
    obtain ⟨c, hc, hfc'⟩ := intermediate_value_Ioo ht.1 hfc ⟨h0r, hgt⟩
    have hc' : c ∈ Ioo t₁ t₂ := ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩
    exact hcos c hc' (by rw [show s - ψ c = π / 2 from hfc', Real.cos_pi_div_two])
  · rw [abs_of_neg hneg] at hgt
    have hlt : s - ψ t < -(π / 2) := by linarith
    obtain ⟨c, hc, hfc'⟩ := intermediate_value_Ioo' ht.1 hfc ⟨hlt, h0l⟩
    have hc' : c ∈ Ioo t₁ t₂ := ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩
    exact hcos c hc' (by rw [show s - ψ c = -(π / 2) from hfc', Real.cos_neg, Real.cos_pi_div_two])

/-- The core statement of Proposition 4.8. -/
theorem steerArcsinStatement : StageAnalysis.SteerArcsinStatement := by
  intro t₁ t₂ s zp Z Z' _ht hs1 hs2 hz0 hz1 hZc hZd hZb hZ0
  have hZ1 : ∀ t ∈ Icc t₁ t₂, -1 ≤ Z t ∧ Z t ≤ 1 := fun t ht ↦ by grind
  have hzsq : 0 < 1 - zp ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - zp ^ 2) := Real.sqrt_pos.mpr hzsq
  refine ⟨⟨?_, ?_, ?_, arcsin_le_div_sqrt hz0 hz1⟩, ?_, ?_⟩
  · rw [hZ0, Real.arcsin_sin hs1.le hs2.le, sub_self]
  · intro t ht
    obtain ⟨hl, hr⟩ := hZ1 t ht
    rw [sub_sub_cancel, Real.sin_arcsin hl hr, Real.cos_arcsin]
    refine ⟨rfl, rfl, ?_, hsqrt_pos, ?_⟩
    · apply Real.sqrt_le_sqrt
      have : Z t ^ 2 ≤ zp ^ 2 := by
        rw [← sq_abs (Z t)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZb t ht) 2
      linarith
    · have hneg : -Z t ≤ zp := by
        obtain ⟨hl', -⟩ := abs_le.mp (hZb t ht)
        linarith
      have h := Real.arcsin_le_arcsin hneg
      rw [Real.arcsin_neg] at h
      linarith
  · intro t ht
    have htI : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self ht
    have hne1 : Z t ≠ -1 := by
      intro h
      obtain ⟨hl', -⟩ := abs_le.mp (hZb t htI)
      linarith
    have hne2 : Z t ≠ 1 := by
      intro h
      obtain ⟨-, hr'⟩ := abs_le.mp (hZb t htI)
      linarith
    have hd := (hasDerivAt_const t s).sub ((Real.hasDerivAt_arcsin hne1 hne2).comp t (hZd t ht))
    refine hd.congr_deriv ?_
    rw [sub_sub_cancel, Real.cos_arcsin]
    ring
  · intro hle t ht
    have h := Real.arcsin_le_arcsin (hle t ht)
    rw [Real.arcsin_sin hs1.le hs2.le] at h
    linarith
  · intro ψ hψc hψ0 hψ t ht
    have hcos : ∀ r ∈ Ioo t₁ t₂, Real.cos (s - ψ r) ≠ 0 := fun r hr ↦ (hψ r hr).1
    have hsin := sin_sub_eq_of_control' hψc hZc hZd hcos (fun r hr ↦ (hψ r hr).2)
      (by rw [hψ0, sub_zero, hZ0]) t ht
    have hb0 : |s - ψ t₁| < π / 2 := by
      rw [hψ0, sub_zero]
      exact abs_lt.mpr ⟨by linarith, hs2⟩
    exact eq_sub_arcsin_of_sin_sub_eq hsin (abs_sub_le_of_cos_ne_zero hψc hb0 hcos t ht)

end Stage1Cores
end StageAux
end Skeleton
end AffineCore
