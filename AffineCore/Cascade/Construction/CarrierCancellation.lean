/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Levels

/-!
# Cancellation of symmetric sums in the `s` mean

In the vorticity source the terms that come from the leading part `N² kap ∂_s²` of the Laplacian
pair levels `i` and `m - i` symmetrically. Their `s` means cancel:
`∑_(i ≤ m) smean (h_i ∂_s h_(m-i))` is zero, being the mean of the `s` derivative of
`½ ∑ h_i h_(m-i)`, and the same holds after integration by parts for the products with `∂_s²` that
appear in `termU5` (`sum_smean_cross_dd_s_dd_s_eq_zero`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CarrierCancellation

open AffineCore.CascadeClasses

/-- On an open `s` invariant set, `∑_(i ≤ m) smean (h_i ∂_s h_(m-i)) = 0` for smooth `s` periodic
`h_i`. -/
private theorem sum_smean_mul_dd_s_eq_zero {U : Set P3} (hU : IsOpen U) (hUs : SCyl U)
    {h : ℕ → P3 → ℝ} (m : ℕ) (hh : ∀ i ≤ m, ContDiffOn ℝ ∞ (h i) U) (hhp : ∀ i ≤ m, SPeriodic (h i))
    {x : P3} (hx : x ∈ U) :
    ∑ i ∈ Finset.range (m + 1), smean (fun y ↦ h i y * dd Ltr.s.vec (h (m - i)) y) x = 0 := by
  set T : ℕ → ℝ := fun i ↦ smean (fun y ↦ h i y * dd Ltr.s.vec (h (m - i)) y) x with hT
  have hanti : ∀ i ∈ Finset.range (m + 1), T i = -T (m - i) := by
    intro i hi
    have hi' : i ≤ m := by have := Finset.mem_range.1 hi; omega
    have him : m - (m - i) = i := by omega
    have hp := smean_dd_s_mul hU hUs (hh (m - i) (Nat.sub_le m i)) (hh i hi')
      (hhp (m - i) (Nat.sub_le m i)) (hhp i hi') hx
    have e : (fun y ↦ dd Ltr.s.vec (h (m - i)) y * h i y)
        = fun y ↦ h i y * dd Ltr.s.vec (h (m - i)) y := funext (fun y ↦ mul_comm _ _)
    simp only [hT, him]
    rw [← e, hp]
  have hrefl : ∑ i ∈ Finset.range (m + 1), T (m - i) = ∑ i ∈ Finset.range (m + 1), T i := by
    have := Finset.sum_range_reflect T (m + 1)
    simpa using this
  have hsum : ∑ i ∈ Finset.range (m + 1), T i = -∑ i ∈ Finset.range (m + 1), T i := by
    calc ∑ i ∈ Finset.range (m + 1), T i = ∑ i ∈ Finset.range (m + 1), -T (m - i) :=
          Finset.sum_congr rfl hanti
      _ = -∑ i ∈ Finset.range (m + 1), T (m - i) := by simp only [Finset.sum_neg_distrib]
      _ = -∑ i ∈ Finset.range (m + 1), T i := by rw [hrefl]
  linarith

/-- The same cancellation with a factor independent of `s`. -/
theorem sum_smean_sIndep_mul_dd_s_eq_zero {U : Set P3} (hU : IsOpen U) (hUs : SCyl U)
    {h : ℕ → P3 → ℝ} {c : P3 → ℝ} (hc : SIndep c) (m : ℕ) (hh : ∀ i ≤ m, ContDiffOn ℝ ∞ (h i) U)
    (hhp : ∀ i ≤ m, SPeriodic (h i)) {x : P3} (hx : x ∈ U) :
    ∑ i ∈ Finset.range (m + 1), smean (fun y ↦ c y * (h i y * dd Ltr.s.vec (h (m - i)) y)) x
      = 0 := by
  have e : ∀ i, smean (fun y ↦ c y * (h i y * dd Ltr.s.vec (h (m - i)) y)) x
      = c x * smean (fun y ↦ h i y * dd Ltr.s.vec (h (m - i)) y) x :=
    fun i ↦ smean_sIndep_mul hc _ x
  simp only [e, ← Finset.mul_sum, sum_smean_mul_dd_s_eq_zero hU hUs m hh hhp hx, mul_zero]

/-- Integration by parts in `s`: `smean (f ∂_s² g) = -smean (∂_s f ∂_s g)` for smooth `s` periodic
`f`, `g`. -/
private theorem smean_mul_dd_s_dd_s {U : Set P3} (hU : IsOpen U) (hUs : SCyl U) {f g : P3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hfp : SPeriodic f) (hgp : SPeriodic g)
    {x : P3} (hx : x ∈ U) :
    smean (fun y ↦ f y * dd Ltr.s.vec (dd Ltr.s.vec g) y) x
      = -smean (fun y ↦ dd Ltr.s.vec f y * dd Ltr.s.vec g y) x := by
  have hp := smean_dd_s_mul hU hUs (contDiffOn_dd hU hg Ltr.s.vec) hf (hgp.dd Ltr.s.vec) hfp hx
  have e1 : (fun y ↦ dd Ltr.s.vec (dd Ltr.s.vec g) y * f y)
      = fun y ↦ f y * dd Ltr.s.vec (dd Ltr.s.vec g) y := funext (fun y ↦ mul_comm _ _)
  have e2 : (fun y ↦ dd Ltr.s.vec g y * dd Ltr.s.vec f y)
      = fun y ↦ dd Ltr.s.vec f y * dd Ltr.s.vec g y := funext (fun y ↦ mul_comm _ _)
  rw [← e1, hp, e2]

/-- On an open `s` invariant set, `∑_(i ≤ m) smean (-(f1_i ∂_s² f0_(m-i)) + f0_i ∂_s² f1_(m-i)) = 0`
for smooth `s` periodic families. -/
theorem sum_smean_cross_dd_s_dd_s_eq_zero {U : Set P3} (hU : IsOpen U) (hUs : SCyl U)
    {f0 f1 : ℕ → P3 → ℝ} (m : ℕ) (hf0 : ∀ i ≤ m, ContDiffOn ℝ ∞ (f0 i) U)
    (hf1 : ∀ i ≤ m, ContDiffOn ℝ ∞ (f1 i) U) (hf0p : ∀ i ≤ m, SPeriodic (f0 i))
    (hf1p : ∀ i ≤ m, SPeriodic (f1 i)) {x : P3} (hx : x ∈ U) :
    ∑ i ∈ Finset.range (m + 1), smean (fun y ↦
      -(f1 i y * dd Ltr.s.vec (dd Ltr.s.vec (f0 (m - i))) y)
        + f0 i y * dd Ltr.s.vec (dd Ltr.s.vec (f1 (m - i))) y) x = 0 := by
  have e : ∀ i ∈ Finset.range (m + 1),
      smean (fun y ↦ -(f1 i y * dd Ltr.s.vec (dd Ltr.s.vec (f0 (m - i))) y)
        + f0 i y * dd Ltr.s.vec (dd Ltr.s.vec (f1 (m - i))) y) x
      = smean (fun y ↦ dd Ltr.s.vec (f1 i) y * dd Ltr.s.vec (f0 (m - i)) y) x
        - smean (fun y ↦ dd Ltr.s.vec (f0 i) y * dd Ltr.s.vec (f1 (m - i)) y) x := by
    intro i hi
    have hi' : i ≤ m := by have := Finset.mem_range.1 hi; omega
    have hmi : m - i ≤ m := Nat.sub_le m i
    have hc1 : SliceCont (fun y ↦ f1 i y * dd Ltr.s.vec (dd Ltr.s.vec (f0 (m - i))) y) x :=
      sliceCont_of_contDiffOn hUs ((hf1 i hi').mul (contDiffOn_dd hU (contDiffOn_dd hU
        (hf0 _ hmi) Ltr.s.vec) Ltr.s.vec)) hx
    have hc2 : SliceCont (fun y ↦ f0 i y * dd Ltr.s.vec (dd Ltr.s.vec (f1 (m - i))) y) x :=
      sliceCont_of_contDiffOn hUs ((hf0 i hi').mul (contDiffOn_dd hU (contDiffOn_dd hU
        (hf1 _ hmi) Ltr.s.vec) Ltr.s.vec)) hx
    have eBA : (fun y ↦ -(f1 i y * dd Ltr.s.vec (dd Ltr.s.vec (f0 (m - i))) y)
          + f0 i y * dd Ltr.s.vec (dd Ltr.s.vec (f1 (m - i))) y)
        = fun y ↦ f0 i y * dd Ltr.s.vec (dd Ltr.s.vec (f1 (m - i))) y
          - f1 i y * dd Ltr.s.vec (dd Ltr.s.vec (f0 (m - i))) y := by
      funext y; ring
    rw [eBA, smean_sub hc2 hc1,
      smean_mul_dd_s_dd_s hU hUs (hf1 i hi') (hf0 (m - i) hmi) (hf1p i hi') (hf0p (m - i) hmi)
        hx,
      smean_mul_dd_s_dd_s hU hUs (hf0 i hi') (hf1 (m - i) hmi) (hf0p i hi') (hf1p (m - i) hmi)
        hx]
    ring
  rw [Finset.sum_congr rfl e]
  set S : ℕ → ℝ := fun j ↦
    smean (fun y ↦ dd Ltr.s.vec (f1 j) y * dd Ltr.s.vec (f0 (m - j)) y) x with hS
  have hS' : ∀ i ∈ Finset.range (m + 1),
      smean (fun y ↦ dd Ltr.s.vec (f0 i) y * dd Ltr.s.vec (f1 (m - i)) y) x = S (m - i) := by
    intro i hi
    have him : m - (m - i) = i := by have := Finset.mem_range.1 hi; omega
    simp only [hS, him]
    congr 1
    funext y
    exact mul_comm _ _
  have hrefl : ∑ i ∈ Finset.range (m + 1), S (m - i) = ∑ i ∈ Finset.range (m + 1), S i := by
    have := Finset.sum_range_reflect S (m + 1)
    simpa using this
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hS', hrefl, sub_self]

end AffineCore.Construction.Cascade.CarrierCancellation
