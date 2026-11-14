/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Velocity
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Layer.Velocity.Packet
import CAS.CEGA
public import BoussinesqBlowup.Layer.Velocity.Expansion

/-!
# Structure bounds and the frozen packet bound

Bounds on the powers of the radius `radN` and their derivatives (`radN_weight_bounds`), the `C^j`
bounds of the parallel and perpendicular parts of the packet velocity
(`exists_cnormV_vParts_ring_le`), and the bound on the frozen fields `wSRing` and `wCRing`
(`exists_cnormV_wS_wC_ring_le`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring

namespace Layer

open PDE

/-- The `sin` coefficient of the packet velocity minus its frozen value
`g / |l N ∇X(0)|² ∇^⊥(l N ∇X(0))`, the part that the frozen packet bound controls. -/
@[expose] def wSRing (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : R2 :=
  vSRing rg xc N l X g K x -
    (g x / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) • Layer.perp ((l : ℝ) • (N • Layer.gradV X 0))

/-- The `cos` coefficient of the packet velocity, which has no frozen part. -/
@[expose] def wCRing (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ)
    (x : R2) : R2 :=
  vCRing rg xc N l X g K x

/-- Derivative of `c (A + y 1) ^ m` in direction `e i`: `c m (A + x 1) ^ (m - 1)` for `i = 1` and
zero otherwise. -/
private theorem radN_weight_bounds_aux1 (A c : ℝ) (m : ℤ) (i : Fin 2) (x : R2) (hx : A + x 1 ≠ 0) :
    fderiv ℝ (fun y : R2 ↦ c * (A + y 1) ^ m) x (e i) =
      c * ((m : ℝ) * (A + x 1) ^ (m - 1)) * (if i = 1 then 1 else 0) := by
  have hp : HasFDerivAt (fun y : R2 ↦ A + y 1) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt).const_add A
  have hz := (hasDerivAt_zpow m (A + x 1) (Or.inl hx)).comp_hasFDerivAt x hp
  have hc : HasFDerivAt (fun y : R2 ↦ c * (A + y 1) ^ m)
      (c • ((m : ℝ) * (A + x 1) ^ (m - 1)) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) x :=
    hz.const_mul c
  rw [hc.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, e]
  by_cases hi : i = 1
  · subst hi; simp
  · have : i = 0 := by omega
    subst this; simp

/-- Iterated derivatives of the radial power `(A + y 1) ^ s` along a word `w` are
`c (A + x 1) ^ (s - |w|)` with `|c| ≤ (|s| + |w|) ^ |w|`. -/
private theorem radN_weight_bounds_aux2 (s : ℤ) (w : List (Fin 2)) : ∃ c : ℝ,
    |c| ≤ ((|(s : ℝ)|) + w.length) ^ w.length ∧
      ∀ (A : ℝ) (x : R2), A + x 1 ≠ 0 →
        iteratedPartialDeriv w (fun y : R2 ↦ (A + y 1) ^ s) x =
          c * (A + x 1) ^ (s - (w.length : ℤ)) := by
  induction w with
  | nil => exact ⟨1, by simp, fun A x _ ↦ by simp [iteratedPartialDeriv_word]⟩
  | cons i w ih =>
    obtain ⟨c, hc, hcw⟩ := ih
    refine ⟨c * ((s : ℝ) - w.length) * (if i = 1 then 1 else 0), ?_, ?_⟩
    · have h1 : |(if i = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      have h2 : |(s : ℝ) - w.length| ≤ |(s : ℝ)| + w.length := by grind
      have h0 : 0 ≤ |(s : ℝ)| + w.length := by positivity
      have hk : |c * ((s : ℝ) - w.length) * (if i = 1 then 1 else 0)| ≤
          (|(s : ℝ)| + w.length) ^ w.length * (|(s : ℝ)| + w.length) := by
        rw [abs_mul, abs_mul]
        calc |c| * |(s : ℝ) - w.length| * |(if i = 1 then (1 : ℝ) else 0)|
            ≤ (|(s : ℝ)| + w.length) ^ w.length * (|(s : ℝ)| + w.length) * 1 :=
              mul_le_mul (mul_le_mul hc h2 (abs_nonneg _) (by positivity)) h1 (abs_nonneg _)
                (by positivity)
          _ = _ := mul_one _
      simp only [List.length_cons, Nat.cast_succ, pow_succ]
      refine hk.trans ?_
      have hb : |(s : ℝ)| + w.length ≤ |(s : ℝ)| + (w.length + 1) := by linarith
      exact mul_le_mul (pow_le_pow_left₀ h0 hb _) hb h0 (by positivity)
    · intro A x hx
      have hcont : Continuous (fun y : R2 ↦ A + y 1) := by fun_prop
      have hopen : IsOpen {y : R2 | A + y 1 ≠ 0} := isOpen_ne_fun hcont continuous_const
      have hev : iteratedPartialDeriv w (fun y : R2 ↦ (A + y 1) ^ s) =ᶠ[𝓝 x]
          (fun y : R2 ↦ c * (A + y 1) ^ (s - (w.length : ℤ))) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) (fun y hy ↦ hcw A y hy)
      change PDE.partialDeriv i _ x = _
      unfold PDE.partialDeriv
      rw [hev.fderiv_eq, show EuclideanSpace.single i (1 : ℝ) = e i from rfl,
          radN_weight_bounds_aux1 A c _ i x hx]
      simp only [List.length_cons, Nat.cast_succ]
      push_cast
      have : (s - (w.length : ℤ) - 1 : ℤ) = s - ((w.length : ℤ) + 1) := by ring
      rw [this]
      ring

/-- For `r₀ / 8 ≤ r ≤ 15 r₀ / 8` an integer power satisfies `r ^ m ≤ 8 ^ |m| r₀ ^ m`. -/
private theorem radN_weight_bounds_wide_s_pot_9_aux3 (r r₀ : ℝ) (hr₀ : 0 < r₀) (h1 : r₀ / 8 ≤ r)
    (h2 : r ≤ 15 * r₀ / 8)
    (m : ℤ) : r ^ m ≤ 8 ^ m.natAbs * r₀ ^ m := by
  have hr : 0 < r := by linarith
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
    calc r ^ n ≤ (8 * r₀) ^ n := by
          apply pow_le_pow_left₀ hr.le; linarith
      _ = 8 ^ n * r₀ ^ n := by rw [mul_pow]
  | negSucc n =>
    simp only [zpow_negSucc, Int.natAbs_negSucc]
    rw [← inv_pow, ← inv_pow, show (8 : ℝ) ^ (n+1) * r₀⁻¹ ^ (n+1) =
        (8 * r₀⁻¹) ^ (n+1) by rw [mul_pow]]
    apply pow_le_pow_left₀ (inv_nonneg.mpr hr.le)
    rw [show 8 * r₀⁻¹ = (r₀ / 8)⁻¹ by field_simp]
    apply inv_anti₀ (by positivity)
    linarith

/-- For an admissible node, the radial weights `r ^ s` with `s ∈ {1, -1, -3}` have derivatives of
order `k` at most `C r₀ ^ (s - k)` on the ball of radius `3 R₀`. -/
theorem radN_weight_bounds_wide (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (rg : RingGeom) (xc : R2), rg.NodeOK xc →
    ∀ s : ℤ, (s = 1 ∨ s = -1 ∨ s = -3) → ∀ w : List (Fin 2), w.length = k →
      ∀ x ∈ Metric.ball (0 : R2) (3 * rg.R₀),
        |iteratedPartialDeriv w (fun y ↦ rg.radN xc y ^ s) x| ≤ C * rg.r₀ ^ (s - (k : ℤ)) := by
  refine ⟨(3 + k) ^ k * 8 ^ (k + 3), by positivity, ?_⟩
  intro rg xc hN s hs w hw x hx
  obtain ⟨c, hc, hcw⟩ := radN_weight_bounds_aux2 s w
  set A : ℝ := rg.r₀ + xc 1 with hA
  have hfun : (fun y ↦ rg.radN xc y ^ s) = (fun y : R2 ↦ (A + y 1) ^ s) := by
    funext y
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply, hA, add_assoc]
  have hN' : ‖xc‖ ≤ rg.R₀ / 2 := hN
  have hxc1 : |xc 1| ≤ rg.R₀ / 2 := by
    have := PiLp.norm_apply_le xc 1
    rw [Real.norm_eq_abs] at this
    exact this.trans hN'
  have hx1 : |x 1| ≤ 3 * rg.R₀ := by
    have := PiLp.norm_apply_le x 1
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Real.norm_eq_abs] at this
    linarith
  have hR := rg.R₀_le
  have hr₀ := rg.r₀_pos
  have hlo : rg.r₀ / 8 ≤ A + x 1 := by grind
  have hhi : A + x 1 ≤ 15 * rg.r₀ / 8 := by grind
  have hpos : 0 < A + x 1 := by linarith
  rw [hfun, hcw A x hpos.ne', hw, abs_mul, abs_of_pos (zpow_pos hpos _)]
  have h3 := radN_weight_bounds_wide_s_pot_9_aux3 (A + x 1) rg.r₀ hr₀ hlo hhi (s - (k : ℤ))
  have hcb : |c| ≤ (3 + (k : ℝ)) ^ k := by
    rw [hw] at hc
    refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have : |(s : ℝ)| ≤ 3 := by rcases hs with h | h | h <;> subst h <;> norm_num
    linarith
  have hnat : (s - (k : ℤ)).natAbs ≤ k + 3 := by rcases hs with h | h | h <;> subst h <;> omega
  have h2b : (8 : ℝ) ^ (s - (k : ℤ)).natAbs ≤ 8 ^ (k + 3) := pow_le_pow_right₀ (by norm_num) hnat
  calc |c| * (A + x 1) ^ (s - (k : ℤ))
      ≤ (3 + (k : ℝ)) ^ k * (8 ^ (s - (k : ℤ)).natAbs * rg.r₀ ^ (s - (k : ℤ))) :=
        mul_le_mul hcb h3 (zpow_pos hpos _).le (by positivity)
    _ ≤ (3 + (k : ℝ)) ^ k * (8 ^ (k + 3) * rg.r₀ ^ (s - (k : ℤ))) := by gcongr
    _ = _ := by ring

/-- The same bound `C r₀ ^ (s - k)` on the ball of radius `R₀`. -/
theorem radN_weight_bounds (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (rg : RingGeom) (xc : R2), rg.NodeOK xc →
    ∀ s : ℤ, (s = 1 ∨ s = -1 ∨ s = -3) → ∀ w : List (Fin 2), w.length = k →
      ∀ x ∈ Metric.ball (0 : R2) rg.R₀,
        |iteratedPartialDeriv w (fun y ↦ rg.radN xc y ^ s) x| ≤ C * rg.r₀ ^ (s - (k : ℤ)) := by
  obtain ⟨C, hC0, hC⟩ := radN_weight_bounds_wide k
  exact ⟨C, hC0, fun rg xc hN s hs w hw x hx ↦
    hC rg xc hN s hs w hw x (Metric.ball_subset_ball (by linarith [rg.R₀_pos]) hx)⟩

/-- The inverse radius `1 / r` at the node offsets is smooth on every ball of radius `ρ ≤ R₀` with
`C^j` norms bounded by one constant `A` for `j ≤ imax`. -/
private theorem lemma42ring_structure_bounds_rinv_aux (rg : RingGeom) (imax : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (xc : R2), rg.NodeOK xc → ∀ (ρ : ℝ), 0 < ρ → ρ ≤ rg.R₀ →
      ContDiffOn ℝ ∞ (fun x ↦ (rg.radN xc x)⁻¹) (Metric.ball (0 : R2) ρ) ∧
      ∀ j ≤ imax, Analysis.cnormOn (Metric.ball (0 : R2) ρ) j (fun x ↦ (rg.radN xc x)⁻¹) ≤
        ENNReal.ofReal A := by
  choose C hC0 hC using radN_weight_bounds
  have hr0 := rg.r₀_pos
  have hL1 : (1 : ℝ) ≤ max 1 rg.r₀⁻¹ := le_max_left _ _
  have hS0 : 0 ≤ (∑ k ∈ Finset.range (imax + 1), C k) * (max 1 rg.r₀⁻¹) ^ (imax + 1) :=
    mul_nonneg (Finset.sum_nonneg fun k _ ↦ hC0 k) (by positivity)
  refine ⟨(∑ k ∈ Finset.range (imax + 1), C k) * (max 1 rg.r₀⁻¹) ^ (imax + 1), hS0, ?_⟩
  intro xc hxc ρ hρ hρR
  have heq : ∀ x : R2, rg.radN xc x = rg.r₀ + (xc 1 + x 1) := fun x ↦ by rfl
  have hpos : ∀ x ∈ Metric.ball (0 : R2) ρ, 0 < rg.radN xc x := by
    intro x hx
    have hx' : ‖x‖ < ρ := by simpa using hx
    have h1 : |xc 1| ≤ ‖xc‖ := by have := PiLp.norm_apply_le xc 1; simpa using this
    have h2 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    have hR := rg.R₀_le
    have hxc' : ‖xc‖ ≤ rg.R₀ / 2 := hxc
    rw [heq]
    have := (abs_le.mp h1).1; have := (abs_le.mp h2).1
    linarith
  constructor
  · have hsm : ContDiff ℝ ∞ (fun x : R2 ↦ rg.radN xc x) := by
      have hfun : (fun x : R2 ↦ rg.radN xc x) =
          fun x ↦ rg.r₀ + (xc 1 + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x) := by rfl
      rw [hfun]
      exact contDiff_const.add (contDiff_const.add
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff)
    exact hsm.contDiffOn.inv fun x hx ↦ (hpos x hx).ne'
  · intro j hj
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
    have hxR : x ∈ Metric.ball (0 : R2) rg.R₀ := Metric.ball_subset_ball hρR hx
    have h1 := hC w.length rg xc hxc (-1) (Or.inr (Or.inl rfl)) w rfl x hxR
    have hfun : (fun y ↦ rg.radN xc y ^ (-1 : ℤ)) = fun y ↦ (rg.radN xc y)⁻¹ :=
      funext fun y ↦ zpow_neg_one _
    rw [hfun] at h1
    refine h1.trans ?_
    have hCle : C w.length ≤ ∑ k ∈ Finset.range (imax + 1), C k :=
      Finset.single_le_sum (fun k _ ↦ hC0 k) (Finset.mem_range.2 (by omega))
    have hz : rg.r₀ ^ ((-1 : ℤ) - (w.length : ℤ)) = (rg.r₀⁻¹) ^ (w.length + 1) := by
      rw [show ((-1 : ℤ) - (w.length : ℤ)) = -((w.length + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
    have hle2 : (rg.r₀⁻¹) ^ (w.length + 1) ≤ (max 1 rg.r₀⁻¹) ^ (imax + 1) :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ hL1 (by omega))
    exact mul_le_mul hCle hle2 (by positivity) (Finset.sum_nonneg fun k _ ↦ hC0 k)

/-- The real and imaginary parts of the truncated amplitude are smooth, supported in the support of
the envelope, and equal to the sums of the parts of the terms `a_k`. -/
theorem contDiff_ARing_re_im (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) ∧
    ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) ∧
    tsupport (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) ⊆ tsupport g ∧
    tsupport (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) ⊆ tsupport g ∧
    ((fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).re) ∧
    ((fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).im) := by
  have hA := fun k ↦ contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
  have hre : (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).re := by
    funext x; unfold ARing; exact Complex.re_sum _ _
  have him : (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).im := by
    funext x; unfold ARing; exact Complex.im_sum _ _
  have hzero : ∀ y, y ∉ tsupport g →
      (ARing rg xc N (Layer.phiL l X) g K y).re = 0 ∧
      (ARing rg xc N (Layer.phiL l X) g K y).im = 0 := by
    intro y hy
    have hk : ∀ k, (aRing rg xc N (Layer.phiL l X) g k y).re = 0 ∧
        (aRing rg xc N (Layer.phiL l X) g k y).im = 0 := by
      intro k
      obtain ⟨-, -, h3, h4⟩ := hA k
      exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg xc N (Layer.phiL l X) g k x).re)
          (fun hx ↦ hy (h3 hx)),
        image_eq_zero_of_notMem_tsupport (f := fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).im)
          (fun hx ↦ hy (h4 hx))⟩
    unfold ARing
    rw [Complex.re_sum, Complex.im_sum]
    exact ⟨Finset.sum_eq_zero fun k _ ↦ (hk k).1, Finset.sum_eq_zero fun k _ ↦ (hk k).2⟩
  refine ⟨?_, ?_, Layer.tsupport_subset_tsupport_of_eq_zero fun y hy ↦ (hzero y hy).1,
    Layer.tsupport_subset_tsupport_of_eq_zero fun y hy ↦ (hzero y hy).2, hre, him⟩
  · rw [hre]; exact ContDiff.sum fun k _ ↦ (hA k).1
  · rw [him]; exact ContDiff.sum fun k _ ↦ (hA k).2.1

/-- Bounds on the truncated amplitude from those of its terms: each part has `C^i` norm on the ball
of radius `2 ℓ'` at most `(K + 1) C₁ (γ + CX) ^ e₁ G0 / (N l)² λ ^ i`. -/
private theorem lemma42ring_structure_bounds_AKb_aux (rg : RingGeom) (imax : ℕ) (C₁ : ℝ)
    (e₁ : ℕ) (hC₁ : 0 ≤ C₁)
    (hak : ∀ (xc : R2), rg.NodeOK xc → ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ),
      PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing rg g ℓ' G0 lam (N * l) imax → ∀ j k : ℕ, j + 2 * k ≤ imax →
          Layer.cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) j (aRing rg xc N (Layer.phiL l X) g k) ≤
            ENNReal.ofReal (C₁ * (γ + CX) ^ e₁ *
              (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)))
    (xc : R2) (hxc : rg.NodeOK xc) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (G0 lam : ℝ)
    (hE : EnvHypRing rg g ℓ' G0 lam (N * l) imax)
    (i K : ℕ) (hiK : i + 2 * K ≤ imax) :
    Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (fun x ↦
      (ARing rg xc N (Layer.phiL l X) g K x).re) ≤
        ENNReal.ofReal ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i))) ∧
    Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (fun x ↦
      (ARing rg xc N (Layer.phiL l X) g K x).im) ≤
        ENNReal.ofReal ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i))) := by
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hN0 : 0 < N := by linarith
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hNl : 0 < N * l := mul_pos hN0 hl0
  have hG0 := hE.G0_nonneg
  have hℓ := h.ℓ'_pos
  have hlam0 : 0 ≤ lam := by
    have h1 := hE.lam_ell
    by_contra hneg
    have : lam * ℓ' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hneg)) hℓ.le
    linarith
  have hq0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 hNl.le
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hE.lam_le
  have hB0 : 0 ≤ C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i) := by positivity
  have hA := fun k ↦ contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g
      hE.smooth hE.supp k
  obtain ⟨-, -, -, -, hre, him⟩ :=
    contDiff_ARing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp K
  have hS : IsOpen (Metric.ball (0 : R2) (2 * ℓ')) := Metric.isOpen_ball
  have hk : ∀ k ∈ Finset.range (K + 1),
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (fun x ↦
        (aRing rg xc N (Layer.phiL l X) g k x).re) ≤
          ENNReal.ofReal (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i)) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (fun x ↦
        (aRing rg xc N (Layer.phiL l X) g k x).im) ≤
          ENNReal.ofReal (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i)) := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hbd := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE i k (by omega)
    have hle : C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ i) ≤
        C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i) := by
      have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
      have h1 : G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ i ≤ G0 / (N * l) ^ 2 * lam ^ i := by
        have : 0 ≤ G0 / (N * l) ^ 2 * lam ^ i := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hbd' := hbd.trans (ENNReal.ofReal_le_ofReal hle)
    unfold Layer.cnormOnC at hbd'
    exact max_le_iff.1 hbd'
  have hcard : ∑ _k ∈ Finset.range (K + 1), C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i) =
      (K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i)) := by norm_num
  constructor
  · rw [hre, ← hcard]
    exact BoussinesqBlowup.Evolution.cnormOn_sum_le hS (Finset.range (K + 1))
      (fun k x ↦ (aRing rg xc N (Layer.phiL l X) g k x).re) (fun k _ ↦ (hA k).1.contDiffOn)
      (fun _ ↦ C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i)) (fun _ _ ↦ hB0)
        (fun k hk' ↦ (hk k hk').1)
  · rw [him, ← hcard]
    exact BoussinesqBlowup.Evolution.cnormOn_sum_le hS (Finset.range (K + 1))
      (fun k x ↦ (aRing rg xc N (Layer.phiL l X) g k x).im) (fun k _ ↦ (hA k).2.1.contDiffOn)
      (fun _ ↦ C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i)) (fun _ _ ↦ hB0)
        (fun k hk' ↦ (hk k hk').2)

/-- Leibniz bound for `r⁻¹ P` with `P` supported in the ball of radius `ℓ'`: the global `C^j` norm
is at most `2 ^ j A b`. -/
private theorem lemma42ring_structure_bounds_comp_aux (rg : RingGeom) (xc : R2) (ℓ' : ℝ)
    (hℓ : 0 < ℓ') (j : ℕ)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hrs : ContDiffOn ℝ ∞ (fun x ↦ (rg.radN xc x)⁻¹) (Metric.ball (0 : R2) (2 * ℓ')))
    (hrb : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j (fun x ↦ (rg.radN xc x)⁻¹) ≤
      ENNReal.ofReal A)
    {P : R2 → ℝ} (hP : ContDiff ℝ ∞ P) (hPs : tsupport P ⊆ Metric.ball (0 : R2) ℓ')
    {b : ℝ} (hb : 0 ≤ b)
    (hPb : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j P ≤ ENNReal.ofReal b) :
    Analysis.cnorm j (fun x ↦ (rg.radN xc x)⁻¹ * P x) ≤ ENNReal.ofReal (2 ^ j * A * b) := by
  have hS : IsOpen (Metric.ball (0 : R2) (2 * ℓ')) := Metric.isOpen_ball
  have hsub : Metric.ball (0 : R2) ℓ' ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hFs : tsupport (fun x ↦ (rg.radN xc x)⁻¹ * P x) ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    ((tsupport_mul_subset_right (f := fun x ↦ (rg.radN xc x)⁻¹) (g := P)).trans hPs).trans hsub
  have hFon : ContDiffOn ℝ ∞ (fun x ↦ (rg.radN xc x)⁻¹ * P x) (Metric.ball (0 : R2) (2 * ℓ')) :=
    hrs.mul hP.contDiffOn
  have hF : ContDiff ℝ ∞ (fun x ↦ (rg.radN xc x)⁻¹ * P x) :=
    BoussinesqBlowup.Evolution.contDiff_of_contDiffOn_of_tsupport hS hFon hFs
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hFs]
  exact BoussinesqBlowup.Evolution.cnormOn_mul_le hS hrs hP.contDiffOn hA0 hb hrb hPb

/-- Arithmetic step of `exists_cnormV_vParts_ring_le` for the parallel parts: the product of the
factor bounds is at most the stated constant times `G0 / (N l) λ ^ j`. -/
private theorem lemma42ring_structure_bounds_par_aux (imax j K e₁ : ℕ)
    (N γ CX C₁ A G0 lam : ℝ) (l : ℕ)
    (hNl : 0 < N * l) (hγ : 1 ≤ γ) (hCX : 0 < CX) (hC₁ : 0 ≤ C₁) (hA0 : 0 ≤ A) (hG0 : 0 ≤ G0)
    (hlam0 : 0 ≤ lam)
    (hj : j ≤ imax) (hK : K ≤ imax) :
    2 ^ j * A * (2 ^ j * (|N * l| * ((K + 1) * (C₁ * (γ + CX) ^ e₁ *
      (G0 / (N * l) ^ 2 * lam ^ j)))) * (2 * γ + CX)) ≤
      2 ^ imax * 2 ^ imax * (2 * ((imax : ℝ) + 1) ^ 2) * C₁ * A * (γ + CX) ^ (e₁ + 1) *
        (G0 / (N * l) * lam ^ j) := by
  rw [abs_of_pos hNl]
  have hXK : 0 ≤ 2 * γ + CX := by linarith
  have hKI : (K : ℝ) + 1 ≤ imax + 1 := by exact_mod_cast (by omega : K + 1 ≤ imax + 1)
  have hI1 : (1 : ℝ) ≤ imax + 1 := by linarith [hKI]
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hj
  have hc1 : G0 / (N * l) ^ 2 * (N * l) = G0 / (N * l) := by grind
  have e1 : 2 ^ j * A * (2 ^ j * (N * l * ((K + 1) * (C₁ * (γ + CX) ^ e₁ *
      (G0 / (N * l) ^ 2 * lam ^ j)))) * (2 * γ + CX)) =
      ((2 ^ j * 2 ^ j) * ((K + 1) * (2 * γ + CX))) *
        ((γ + CX) ^ e₁ * (A * C₁ * ((G0 / (N * l) ^ 2 * (N * l)) * lam ^ j))) := by
    linarith
  have e2 : 2 ^ imax * 2 ^ imax * (2 * ((imax : ℝ) + 1) ^ 2) * C₁ * A * (γ + CX) ^ (e₁ + 1) *
      (G0 / (N * l) * lam ^ j) =
      ((2 ^ imax * 2 ^ imax) * (((imax : ℝ) + 1) ^ 2 * (2 * (γ + CX)))) *
        ((γ + CX) ^ e₁ * (A * C₁ * (G0 / (N * l) * lam ^ j))) := by ring
  rw [e1, hc1, e2]
  have hsq : (imax : ℝ) + 1 ≤ ((imax : ℝ) + 1) ^ 2 := le_self_pow₀ hI1 two_ne_zero
  have hK2 : (K : ℝ) + 1 ≤ ((imax : ℝ) + 1) ^ 2 := hKI.trans hsq
  have hA1 : ((K : ℝ) + 1) * (2 * γ + CX) ≤ ((imax : ℝ) + 1) ^ 2 * (2 * (γ + CX)) :=
    mul_le_mul hK2 (by linarith) hXK (by positivity)
  have hA2 : (2 : ℝ) ^ j * 2 ^ j ≤ 2 ^ imax * 2 ^ imax :=
    mul_le_mul h2j h2j (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hA2 hA1 (by positivity) (by positivity))
      (by positivity)

/-- Arithmetic step of `exists_cnormV_vParts_ring_le` for the perpendicular parts, which gain the
extra factor `λ / (N l)`. -/
private theorem lemma42ring_structure_bounds_perp_aux (imax j K e₁ : ℕ)
    (N γ CX C₁ A G0 lam : ℝ) (l : ℕ)
    (hNl : 0 < N * l) (hγ : 1 ≤ γ) (hCX : 0 < CX) (hC₁ : 0 ≤ C₁) (hA0 : 0 ≤ A) (hG0 : 0 ≤ G0)
    (hlam0 : 0 ≤ lam)
    (hj : j ≤ imax) (hK : K ≤ imax) :
    2 ^ j * A *
      (|(1 : ℝ)| * ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ (j + 1))))) ≤
      2 ^ imax * 2 ^ imax * (2 * ((imax : ℝ) + 1) ^ 2) * C₁ * A * (γ + CX) ^ (e₁ + 1) *
        (G0 / (N * l) * (lam / (N * l)) * lam ^ j) := by
  rw [abs_one, one_mul]
  have hb1 : 1 ≤ γ + CX := by linarith
  have hKI : (K : ℝ) + 1 ≤ imax + 1 := by exact_mod_cast (by omega : K + 1 ≤ imax + 1)
  have hI1 : (1 : ℝ) ≤ imax + 1 := by linarith [hKI]
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hj
  have h2I : (1 : ℝ) ≤ 2 ^ imax := one_le_pow₀ (by norm_num)
  have hpe : (γ + CX) ^ e₁ ≤ (γ + CX) ^ (e₁ + 1) := pow_le_pow_right₀ hb1 (by omega)
  have hc2 : G0 / (N * l) ^ 2 * lam ^ (j + 1) = G0 / (N * l) * (lam / (N * l)) * lam ^ j := by ring
  have e1 : 2 ^ j * A * ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ (j + 1)))) =
      (2 ^ j * (K + 1)) * ((γ + CX) ^ e₁ * (A * C₁ * (G0 / (N * l) ^ 2 * lam ^ (j + 1)))) := by
    linarith
  have e2 : 2 ^ imax * 2 ^ imax * (2 * ((imax : ℝ) + 1) ^ 2) * C₁ * A * (γ + CX) ^ (e₁ + 1) *
      (G0 / (N * l) * (lam / (N * l)) * lam ^ j) =
      ((2 ^ imax * 2 ^ imax) * (2 * ((imax : ℝ) + 1) ^ 2)) *
        ((γ + CX) ^ (e₁ + 1) * (A * C₁ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j))) := by linarith
  rw [e1, hc2, e2]
  have hsq : (imax : ℝ) + 1 ≤ ((imax : ℝ) + 1) ^ 2 := le_self_pow₀ hI1 two_ne_zero
  have hK2 : (K : ℝ) + 1 ≤ 2 * ((imax : ℝ) + 1) ^ 2 :=
    (hKI.trans hsq).trans (le_mul_of_one_le_left (by positivity) one_le_two)
  have hA2 : (2 : ℝ) ^ j ≤ 2 ^ imax * 2 ^ imax :=
    h2j.trans (le_mul_of_one_le_right (by positivity) h2I)
  exact mul_le_mul (mul_le_mul hA2 hK2 (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right hpe (by positivity)) (by positivity) (by positivity)

/-- Components of the four parts of the packet velocity written as `r⁻¹` times derivatives of the
real or imaginary amplitude and of the phase. -/
private theorem lemma42ring_structure_bounds_compo_aux (rg : RingGeom) (xc : R2) (N : ℝ)
    (l : ℕ) (X : R2 → ℝ)
    (g : R2 → ℝ) (K : ℕ) :
    ((fun x ↦ vParSRing rg xc N l X g K x 0) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((-(N * l) * (ARing rg xc N (Layer.phiL l X) g K x).re) * iteratedPartialDeriv [1] X x)) ∧
    ((fun x ↦ vParSRing rg xc N l X g K x 1) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((N * l * (ARing rg xc N (Layer.phiL l X) g K x).re) * iteratedPartialDeriv [0] X x)) ∧
    ((fun x ↦ vParCRing rg xc N l X g K x 0) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((-(N * l) * (ARing rg xc N (Layer.phiL l X) g K x).im) * iteratedPartialDeriv [1] X x)) ∧
    ((fun x ↦ vParCRing rg xc N l X g K x 1) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((N * l * (ARing rg xc N (Layer.phiL l X) g K x).im) * iteratedPartialDeriv [0] X x)) ∧
    ((fun x ↦ vPerpSRing rg xc N l X g K x 0) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((-1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x)) ∧
    ((fun x ↦ vPerpSRing rg xc N l X g K x 1) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x)) ∧
    ((fun x ↦ vPerpCRing rg xc N l X g K x 0) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x)) ∧
    ((fun x ↦ vPerpCRing rg xc N l X g K x 1) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((-1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦
        (ARing rg xc N (Layer.phiL l X) g K y).re) x)) := by
  have hpd : ∀ (i : Fin 2) (f : R2 → ℝ) (x : R2), pd i f x = iteratedPartialDeriv [i] f x :=
    fun _ _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x; unfold vParSRing perpGrad; simp [e, hpd]; ring
  · funext x; unfold vParSRing perpGrad; simp [e, hpd]; ring
  · funext x; unfold vParCRing perpGrad; simp [e, hpd]; ring
  · funext x; unfold vParCRing perpGrad; simp [e, hpd]; ring
  · funext x; unfold vPerpSRing perpGrad; simp [e, hpd]
  · funext x; unfold vPerpSRing perpGrad; simp [e, hpd]
  · funext x; unfold vPerpCRing perpGrad; simp [e, hpd]
  · funext x; unfold vPerpCRing perpGrad; simp [e, hpd]

/-- Lemma 4.2 on the ring, the structure bounds: the parallel parts of the packet velocity have
`C^j` norm at most `C (γ + CX) ^ e G0 / (N l) λ ^ j`, and the perpendicular parts at most that times
`λ / (N l)`. -/
theorem exists_cnormV_vParts_ring_le : ∀ (rg : RingGeom) (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ j K : ℕ, j + 2 * K + 1 ≤ imax →
        Layer.cnormV j (vParSRing rg xc N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (vParCRing rg xc N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (vPerpSRing rg xc N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (vPerpCRing rg xc N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
  intro rg imax
  obtain ⟨C₁, hC₁, e₁, hak⟩ := exists_cnormOnC_aRing_le rg imax
  obtain ⟨A, hA0, hA⟩ := lemma42ring_structure_bounds_rinv_aux rg imax
  refine ⟨2 ^ imax * 2 ^ imax * (2 * ((imax : ℝ) + 1) ^ 2) * C₁ * A, by positivity, e₁ + 1, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE j K hjK
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 < (l : ℝ) := by linarith
  have hNl : 0 < N * l := mul_pos hN0 hl0
  have hG0 := hE.G0_nonneg
  have hℓ := h.ℓ'_pos
  have hℓR : 2 * ℓ' ≤ rg.R₀ := by
    have := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hlam0 : 0 ≤ lam := by
    have h1 := hE.lam_ell
    by_contra hneg
    have : lam * ℓ' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hneg)) hℓ.le
    linarith
  have hS : IsOpen (Metric.ball (0 : R2) (2 * ℓ')) := Metric.isOpen_ball
  obtain ⟨hrs, hrb⟩ := hA xc hxc (2 * ℓ') (by linarith) hℓR
  have hrbj := hrb j (by omega)
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
  have hXK : 0 ≤ 2 * γ + CX := by linarith
  have hXis : ∀ i : Fin 2, ContDiff ℝ ∞ (iteratedPartialDeriv [i] X) :=
    fun i ↦ contDiff_top_iteratedPartialDeriv hXs [i]
  have hXi : ∀ i : Fin 2,
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j (iteratedPartialDeriv [i] X) ≤
        ENNReal.ofReal (2 * γ + CX) := by
    intro i
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w _ y hy ↦ ?_
    rw [← Analysis.iterPartial_append]
    exact hXb (w ++ [i]) (by simp) y hy
  obtain ⟨hreS, himS, hreT, himT, -, -⟩ :=
    contDiff_ARing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp K
  have hBj0 : 0 ≤ (K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ j)) := by positivity
  have hBj10 : 0 ≤ (K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ (j + 1))) := by
    positivity
  obtain ⟨hbjR, hbjI⟩ := lemma42ring_structure_bounds_AKb_aux rg imax C₁ e₁ hC₁ hak xc hxc X
      M γ CX ℓ' h N hN
    l hl g G0 lam hE j K (by omega)
  obtain ⟨hbj1R, hbj1I⟩ := lemma42ring_structure_bounds_AKb_aux rg imax C₁ e₁ hC₁ hak xc hxc X
      M γ CX ℓ' h N hN
    l hl g G0 lam hE (j + 1) K (by omega)
  have hPpar : ∀ (c : ℝ) (i : Fin 2) (a : R2 → ℝ), ContDiff ℝ ∞ a → tsupport a ⊆ tsupport g →
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j a ≤
        ENNReal.ofReal ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ j))) →
      Analysis.cnorm j (fun x ↦ (rg.radN xc x)⁻¹ * ((c * a x) * iteratedPartialDeriv [i] X x)) ≤
        ENNReal.ofReal (2 ^ j * A * (2 ^ j * (|c| * ((K + 1) * (C₁ * (γ + CX) ^ e₁ *
          (G0 / (N * l) ^ 2 * lam ^ j)))) * (2 * γ + CX))) := by
    intro c i a ha has hab
    have hPb := BoussinesqBlowup.Evolution.cnormOn_mul_le hS (contDiff_const.mul ha).contDiffOn
        (hXis i).contDiffOn
      (by positivity) hXK (BoussinesqBlowup.Evolution.cnormOn_const_mul_le c hab) (hXi i)
    have hPs : tsupport (fun x ↦ (c * a x) * iteratedPartialDeriv [i] X x) ⊆
        Metric.ball (0 : R2) ℓ' :=
      ((tsupport_mul_subset_left (f := fun x ↦ c * a x) (g := iteratedPartialDeriv [i] X)).trans
        (tsupport_mul_subset_right (f := fun _ : R2 ↦ c) (g := a))).trans (has.trans hE.supp)
    exact lemma42ring_structure_bounds_comp_aux rg xc ℓ' hℓ j hA0 hrs hrbj
      ((contDiff_const.mul ha).mul (hXis i)) hPs (by positivity) hPb
  have hPperp : ∀ (c : ℝ) (i : Fin 2) (a : R2 → ℝ), ContDiff ℝ ∞ a → tsupport a ⊆ tsupport g →
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) (j + 1) a ≤
        ENNReal.ofReal ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ (j + 1)))) →
      Analysis.cnorm j (fun x ↦ (rg.radN xc x)⁻¹ * (c * iteratedPartialDeriv [i] a x)) ≤
        ENNReal.ofReal (2 ^ j * A * (|c| * ((K + 1) * (C₁ * (γ + CX) ^ e₁ *
          (G0 / (N * l) ^ 2 * lam ^ (j + 1)))))) := by
    intro c i a ha has hab
    have hda : ContDiff ℝ ∞ (iteratedPartialDeriv [i] a) := contDiff_top_iteratedPartialDeriv ha [i]
    have hPb : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j (fun x ↦
        c * iteratedPartialDeriv [i] a x) ≤
        ENNReal.ofReal
          (|c| * ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ (j + 1))))) :=
      BoussinesqBlowup.Evolution.cnormOn_const_mul_le c
        ((BoussinesqBlowup.Evolution.cnormOn_partialDeriv_le j a i).trans hab)
    have hPs : tsupport (fun x ↦ c * iteratedPartialDeriv [i] a x) ⊆ Metric.ball (0 : R2) ℓ' :=
      ((tsupport_mul_subset_right (f := fun _ : R2 ↦ c) (g := iteratedPartialDeriv [i] a)).trans
        (tsupport_iteratedPartialDeriv_subset [i] _)).trans (has.trans hE.supp)
    exact lemma42ring_structure_bounds_comp_aux rg xc ℓ' hℓ j hA0 hrs hrbj
      (contDiff_const.mul hda) hPs (by positivity) hPb
  obtain ⟨ePS0, ePS1, ePC0, ePC1, eQS0, eQS1, eQC0, eQC1⟩ :=
    lemma42ring_structure_bounds_compo_aux rg xc N l X g K
  have hparR := lemma42ring_structure_bounds_par_aux imax j K e₁ N γ CX C₁ A G0 lam l hNl hγ
      hCX hC₁ hA0 hG0
    hlam0 (by omega) (by omega)
  have hperpR := lemma42ring_structure_bounds_perp_aux imax j K e₁ N γ CX C₁ A G0 lam l hNl hγ
      hCX hC₁ hA0 hG0
    hlam0 (by omega) (by omega)
  have habsneg : |(-(N * l))| = |N * l| := abs_neg _
  have habs1 : |(-1 : ℝ)| = |(1 : ℝ)| := by norm_num
  have hPS0 := hPpar (-(N * l)) 1 _ hreS hreT hbjR
  have hPS1 := hPpar (N * l) 0 _ hreS hreT hbjR
  have hPC0 := hPpar (-(N * l)) 1 _ himS himT hbjI
  have hPC1 := hPpar (N * l) 0 _ himS himT hbjI
  rw [habsneg] at hPS0 hPC0
  have hQS0 := hPperp (-1 : ℝ) 1 _ himS himT hbj1I
  have hQS1 := hPperp (1 : ℝ) 0 _ himS himT hbj1I
  have hQC0 := hPperp (1 : ℝ) 1 _ hreS hreT hbj1R
  have hQC1 := hPperp (-1 : ℝ) 0 _ hreS hreT hbj1R
  rw [habs1] at hQS0 hQC1
  unfold Layer.cnormV
  rw [ePS0, ePS1, ePC0, ePC1, eQS0, eQS1, eQC0, eQC1]
  refine ⟨max_le (hPS0.trans (ENNReal.ofReal_le_ofReal hparR))
      (hPS1.trans (ENNReal.ofReal_le_ofReal hparR)),
    max_le (hPC0.trans (ENNReal.ofReal_le_ofReal hparR))
      (hPC1.trans (ENNReal.ofReal_le_ofReal hparR)),
    max_le (hQS0.trans (ENNReal.ofReal_le_ofReal hperpR))
      (hQS1.trans (ENNReal.ofReal_le_ofReal hperpR)),
    max_le (hQC0.trans (ENNReal.ofReal_le_ofReal hperpR))
      (hQC1.trans (ENNReal.ofReal_le_ofReal hperpR))⟩

/-- Facts about a phase in the ring regime on the ball of radius `2 ℓ'`: smooth, derivatives of
order at least 1 at most `2 γ + CX`, first derivatives within `CX ℓ'` of their values at 0, and
`|∇X|² ≥ 1/9`. -/
theorem phaseRegimeRing_bounds (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ') :
    ContDiff ℝ (⊤ : ℕ∞) X ∧
    (∀ v : List (Fin 2), 1 ≤ v.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), |iteratedPartialDeriv v X y| ≤ 2 * γ + CX) ∧
    (∀ (k : Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv [k] X y - iteratedPartialDeriv [k] X 0| ≤ CX * ℓ') ∧
    (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ Layer.gradSq X y) := by
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXG : X = Analysis.Poly.eval G := funext hG
  obtain ⟨hsm, hvan⟩ := Layer.poly_eval_high_deriv_eq_zero G
  rw [← hXG] at hsm hvan
  have hCX := h.CX_pos
  have hγ := h.one_le_γ
  have hℓ := h.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := h.ℓ'_le.trans (min_le_left _ _)
  refine ⟨hsm, fun v hv y hy ↦ ?_, fun k y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases lt_or_ge M v.length with hM | hM
    · rw [hvan v hM]; simp only [abs_zero]; linarith
    rcases eq_or_lt_of_le hv with h1 | h2
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp h1.symm
      have hb := (phaseRing_grad_band_X rg X M γ CX ℓ' h y hy).2
      unfold gradSize at hb
      have hle : |iteratedPartialDeriv [i] X y| ≤ ‖fderiv ℝ X y‖ := by
        change |fderiv ℝ X y (EuclideanSpace.single i (1 : ℝ))| ≤ _
        have h1 := (fderiv ℝ X y).le_opNorm (EuclideanSpace.single i (1 : ℝ))
        rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
        exact h1
      linarith
    · have hn := h.hx.nonlin v.length (by omega)
      have hpow : ℓ' ^ (max (2 - v.length) 0) ≤ 1 := pow_le_one₀ hℓ.le hℓ1
      have hr : 0 ≤ CX * ℓ' ^ (max (2 - v.length) 0) := by positivity
      have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hr hn v le_rfl y hy
      obtain ⟨hTsm, hTvan⟩ := Layer.taylorTrunc_one_high_deriv_eq_zero X
      have hfun : (fun x ↦ X x - Analysis.taylorTrunc 1 X x) =
          fun x ↦ X x + (-1 : ℝ) * Analysis.taylorTrunc 1 X x := by grind
      have hXn : ContDiff ℝ v.length X := hsm.of_le (by exact_mod_cast le_top)
      have hTn : ContDiff ℝ v.length (fun x ↦ (-1 : ℝ) * Analysis.taylorTrunc 1 X x) :=
        (contDiff_const.mul hTsm).of_le (by exact_mod_cast le_top)
      rw [hfun, Analysis.iterPartial_add hXn hTn v le_rfl] at hpt
      simp only [Analysis.iterPartial_const_mul, hTvan v (by omega), mul_zero, add_zero] at hpt
      have : CX * ℓ' ^ (max (2 - v.length) 0) ≤ CX := by nlinarith
      linarith
  · have hdev := h.hx.grad_dev y hy
    have h1 := (fderiv ℝ X y - fderiv ℝ X 0).le_opNorm (EuclideanSpace.single k (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans hdev
  · have hb := (phaseRing_grad_band_X rg X M γ CX ℓ' h y hy).1
    unfold gradSize at hb
    set L := fderiv ℝ X y
    have hgs : Layer.gradSq X y = L (e 0) ^ 2 + L (e 1) ^ 2 := rfl
    have hgs0 : 0 ≤ Layer.gradSq X y := by rw [hgs]; positivity
    have hop : ‖L‖ ≤ Real.sqrt (Layer.gradSq X y) := by
      refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun v ↦ ?_
      rw [Layer.linearForm_apply_eq_coord L v, Real.norm_eq_abs, hgs]
      have hv : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs]
      rw [hv, ← Real.sqrt_mul (by positivity)]
      apply Real.abs_le_sqrt
      nlinarith [sq_nonneg (v 0 * L (e 1) - v 1 * L (e 0))]
    nlinarith [Real.sq_sqrt hgs0, Real.sqrt_nonneg (Layer.gradSq X y)]

/-- Derivatives of order at most `n` of `1 / r` on the ball of radius `R₀` are bounded uniformly
over admissible nodes. -/
private theorem lemma42ring_frozen_bound_rw_aux (rg : RingGeom) : ∀ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (xc : R2), rg.NodeOK xc → ∀ w : List (Fin 2), w.length ≤ n →
      ∀ x ∈ Metric.ball (0 : R2) rg.R₀,
        |iteratedPartialDeriv w (fun y ↦ rg.radN xc y ^ (-1 : ℤ)) x| ≤ A
  | 0 => by
      obtain ⟨C, hC, hb⟩ := radN_weight_bounds 0
      refine ⟨C * rg.r₀ ^ ((-1 : ℤ) - ((0 : ℕ) : ℤ)), mul_nonneg hC (zpow_nonneg rg.r₀_pos.le _),
        fun xc hxc w hw x hx ↦ ?_⟩
      exact hb rg xc hxc (-1) (Or.inr (Or.inl rfl)) w (by omega) x hx
  | n + 1 => by
      obtain ⟨A, hA, hb⟩ := lemma42ring_frozen_bound_rw_aux rg n
      obtain ⟨C, hC, hc⟩ := radN_weight_bounds (n + 1)
      have hC' : 0 ≤ C * rg.r₀ ^ ((-1 : ℤ) - ((n + 1 : ℕ) : ℤ)) :=
        mul_nonneg hC (zpow_nonneg rg.r₀_pos.le _)
      refine ⟨A + C * rg.r₀ ^ ((-1 : ℤ) - ((n + 1 : ℕ) : ℤ)), add_nonneg hA hC',
          fun xc hxc w hw x hx ↦ ?_⟩
      rcases Nat.lt_or_ge w.length (n + 1) with h1 | h2
      · exact (hb xc hxc w (by omega) x hx).trans (le_add_of_nonneg_right hC')
      · exact (hc rg xc hxc (-1) (Or.inr (Or.inl rfl)) w (le_antisymm hw h2) x hx).trans
          (le_add_of_nonneg_left hA)

/-- A smooth function equal to `1 / r` on the ball of radius `3 R₀ / 4` about an admissible node,
with the same derivatives there. -/
theorem exists_smooth_inv_radN (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc) :
    ∃ ρ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧
      (∀ y ∈ Metric.ball (0 : R2) (3 / 4 * rg.R₀), ρ y = (rg.radN xc y)⁻¹) ∧
      (∀ w : List (Fin 2), ∀ y ∈ Metric.ball (0 : R2) (3 / 4 * rg.R₀),
        iteratedPartialDeriv w ρ y =
          iteratedPartialDeriv w (fun z ↦ rg.radN xc z ^ (-1 : ℤ)) y) := by
  have hR := rg.R₀_pos
  let χ : ContDiffBump (0 : R2) := ⟨3 / 4 * rg.R₀, 7 / 8 * rg.R₀, by positivity, by linarith⟩
  have hrad_eq : (fun y ↦ rg.radN xc y) = fun y ↦ (rg.r₀ + xc 1) + y 1 := by cas
  have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ rg.radN xc y) := by
    rw [hrad_eq]
    exact contDiff_const.add (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hpos := radN_pos_of_mem_ball rg xc hxc
  refine ⟨fun y ↦ χ y * (rg.radN xc y)⁻¹, ?_, ?_, ?_⟩
  · refine Layer.contDiff_of_contDiffOn_tsupport_subset (U := Metric.ball (0 : R2) rg.R₀)
        Metric.isOpen_ball ?_ ?_
    · exact χ.contDiff.contDiffOn.mul (hrad.contDiffOn.inv fun y hy ↦ (hpos y hy).ne')
    · refine (tsupport_mul_subset_left (f := fun y ↦ χ y) (g := fun y ↦ (rg.radN xc y)⁻¹)).trans ?_
      rw [χ.tsupport_eq]
      exact Metric.closedBall_subset_ball (by change 7 / 8 * rg.R₀ < rg.R₀; linarith)
  · intro y hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [h1, one_mul]
  · intro w y hy
    refine Layer.iteratedPartialDeriv_congr_of_eqOn Metric.isOpen_ball (fun z hz ↦ ?_) w y hy
    have h1 : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp only [h1, one_mul, zpow_neg_one]

/-- The difference between `∂_i X / |∇X|²` and its value at 0 has derivatives of order `|v|` at most
a constant times `(γ + CX) ^ (et + 3) ℓ' λ ^ |v|` on the ball of radius `3 ℓ' / 2`. -/
private theorem lemma42ring_frozen_bound_T_aux (imax : ℕ) (Qt : ℝ) (et : ℕ) (hQt : 0 ≤ Qt)
    (X : R2 → ℝ) (γ CX ℓ' : ℝ) (hℓ : 0 < ℓ') (hγ : 1 ≤ γ) (hCX : 0 < CX)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXb : ∀ v : List (Fin 2), 1 ≤ v.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), |iteratedPartialDeriv v X y| ≤ 2 * γ + CX)
    (hdev : ∀ (k : Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv [k] X y - iteratedPartialDeriv [k] X 0| ≤ CX * ℓ')
    (hgs9 : ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ Layer.gradSq X y)
    (qt : R2 → ℝ) (hqs : ContDiff ℝ (⊤ : ℕ∞) qt)
    (hqV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (Layer.gradSq X y)⁻¹)
    (hqB : ∀ w : List (Fin 2), w.length ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et)
    (lam : ℝ) (hlam : 1 ≤ lam) (hlamℓ : 1 ≤ lam * ℓ') (j : ℕ) (hj : j ≤ imax)
    (s : ℝ) (hs : |s| = 1) (i : Fin 2) :
    ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv v (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
          s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹) y| ≤
        (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' * lam ^ v.length := by
  have hb1 : 1 ≤ γ + CX := by linarith only [hγ, hCX]
  have hB1 : 2 * γ + CX ≤ 2 * (γ + CX) := by linarith only [hCX]
  have hB1nn : 0 ≤ 2 * γ + CX := by linarith only [hγ, hCX]
  have hUS : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball 0 (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith only [hℓ])
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.mem_ball_self (by linarith only [hℓ])
  have hX1 : ∀ (k : Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv [k] X y| ≤ 2 * γ + CX :=
    fun k y hy ↦ hXb [k] (by simp) y hy
  have hgs_eq : ∀ y, Layer.gradSq X y = iteratedPartialDeriv [0] X y ^ 2 +
      iteratedPartialDeriv [1] X y ^ 2 :=
    fun y ↦ rfl
  have hpet : 1 ≤ (γ + CX) ^ et := one_le_pow₀ hb1
  have hcoef0 : 0 ≤ 2 ^ (imax + 1) * Qt + 2000 := by positivity
  have h1944 : (1944 : ℝ) ≤ 2 ^ (imax + 1) * Qt + 2000 := by
    have : 0 ≤ 2 ^ (imax + 1) * Qt := by positivity
    linarith only [this]
  have hKey : 1944 * ((γ + CX) ^ 3 * ℓ') ≤ (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^
      (et + 3) * ℓ' := by
    have hc := mul_le_mul h1944 hpet zero_le_one hcoef0
    have hnn : 0 ≤ (γ + CX) ^ 3 * ℓ' := by positivity
    have := mul_le_mul_of_nonneg_right hc hnn
    calc 1944 * ((γ + CX) ^ 3 * ℓ') = 1944 * 1 * ((γ + CX) ^ 3 * ℓ') := by ring
      _ ≤ (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ et * ((γ + CX) ^ 3 * ℓ') := this
      _ = (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' := by rw [pow_add]; ring
  have hPi : ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv [i] X) :=
    contDiff_top_iteratedPartialDeriv hXs [i]
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ s * iteratedPartialDeriv [i] X y) := contDiff_const.mul hPi
  have hQP : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y)) := hqs.mul hP
  have hsplit : (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
      s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹) =
      fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) +
        (-(s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹)) := by rfl
  intro v hv y hy
  have hyS := hUS hy
  have hG := hgs9 y hyS
  have hG0 := hgs9 0 h0S
  rcases v with _ | ⟨k, v'⟩
  · have halg := Layer.abs_div_sub_div_le (iteratedPartialDeriv [i] X y)
        (iteratedPartialDeriv [i] X 0)
      (iteratedPartialDeriv [0] X y) (iteratedPartialDeriv [0] X 0) (iteratedPartialDeriv [1] X y)
      (iteratedPartialDeriv [1] X 0) (2 * γ + CX) (CX * ℓ') hB1nn (by positivity)
      (hX1 i 0 h0S) (hX1 0 y hyS) (hX1 0 0 h0S) (hX1 1 y hyS) (hX1 1 0 h0S)
      (hdev i y hyS) (hdev 0 y hyS) (hdev 1 y hyS) (hgs_eq y ▸ hG) (hgs_eq 0 ▸ hG0)
    rw [← hgs_eq y, ← hgs_eq 0] at halg
    have hval : qt y * (s * iteratedPartialDeriv [i] X y) - s * iteratedPartialDeriv [i] X 0 *
        (Layer.gradSq X 0)⁻¹ =
        s * ((iteratedPartialDeriv [i] X y * Layer.gradSq X 0 -
          iteratedPartialDeriv [i] X 0 * Layer.gradSq X y) /
          (Layer.gradSq X y * Layer.gradSq X 0)) := by
      rw [hqV y hy]; field_simp
    change |qt y * (s * iteratedPartialDeriv [i] X y) - s * iteratedPartialDeriv [i] X 0 *
        (Layer.gradSq X 0)⁻¹| ≤ _
    rw [hval, abs_mul, hs, one_mul]
    simp only [List.length_nil, pow_zero, mul_one]
    refine halg.trans ?_
    have h1 : 486 * (2 * γ + CX) ^ 2 * (CX * ℓ') ≤ 1944 * ((γ + CX) ^ 3 * ℓ') := by
      have hsq : (2 * γ + CX) ^ 2 ≤ (2 * (γ + CX)) ^ 2 := pow_le_pow_left₀ hB1nn hB1 2
      have hnn1 : 0 ≤ CX * ℓ' := by positivity
      have p1 := mul_le_mul_of_nonneg_right hsq hnn1
      have hCXle : CX ≤ γ + CX := by linarith only [hγ]
      have hnn2 : 0 ≤ (γ + CX) ^ 2 * ℓ' := by positivity
      have p2 := mul_le_mul_of_nonneg_right hCXle hnn2
      nlinarith only [p1, p2]
    exact h1.trans hKey
  · have hTn : ContDiff ℝ (k :: v').length (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y)) :=
      hQP.of_le (by exact_mod_cast le_top)
    have hCn : ContDiff ℝ (k :: v').length
        (fun _ : R2 ↦ -(s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹)) := contDiff_const
    rw [hsplit, Analysis.iterPartial_add hTn hCn (k :: v') le_rfl,
      Analysis.iterPartial_const _ (k :: v') (List.cons_ne_nil _ _)]
    simp only [add_zero]
    have hA : ∀ u : List (Fin 2), u.length ≤ j → ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv u qt z| ≤ Qt * (γ + CX) ^ et :=
          fun u hu z hz ↦ hqB u (hu.trans hj) z hz
    have hB : ∀ u : List (Fin 2), u.length ≤ j → ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv u (fun y ↦ s * iteratedPartialDeriv [i] X y) z| ≤ 2 * γ + CX := by
      intro u _ z hz
      rw [Analysis.iterPartial_const_mul, abs_mul, hs, one_mul, ← Analysis.iterPartial_append]
      exact hXb (u ++ [i]) (by simp) z (hUS hz)
    have hprod := Layer.abs_iteratedPartialDeriv_mul_le (Metric.ball (0 : R2) (3 / 2 * ℓ')) j qt
      (fun y ↦ s * iteratedPartialDeriv [i] X y) (Qt * (γ + CX) ^ et) (2 * γ + CX) hqs hP hA hB
      (k :: v') hv y hy
    refine hprod.trans ?_
    have hlen : 1 ≤ (k :: v').length := by simp
    have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hj
    have hpow3 : (γ + CX) ^ (et + 1) ≤ (γ + CX) ^ (et + 3) := pow_le_pow_right₀ hb1 (by omega)
    have h4 : (1 : ℝ) ≤ ℓ' * lam ^ (k :: v').length := by
      have : lam ^ 1 ≤ lam ^ (k :: v').length := pow_le_pow_right₀ hlam hlen
      rw [pow_one] at this
      nlinarith only [this, hlamℓ, hℓ, hlam]
    calc 2 ^ j * (Qt * (γ + CX) ^ et) * (2 * γ + CX)
        ≤ 2 ^ imax * (Qt * (γ + CX) ^ et) * (2 * (γ + CX)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2j (by positivity)) hB1 hB1nn (by positivity)
      _ = (2 ^ (imax + 1) * Qt) * (γ + CX) ^ (et + 1) := by ring
      _ ≤ (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) :=
          mul_le_mul (by linarith only []) hpow3 (by positivity) hcoef0
      _ = (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * 1 := by ring
      _ ≤ (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) *
            (ℓ' * lam ^ (k :: v').length) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring

/-- The same difference multiplied by `g / (N l)` has derivatives at most `2 ^ j G0 / (N l)` times
that constant `ℓ' λ ^ j`. -/
private theorem lemma42ring_frozen_bound_M_aux (rg : RingGeom) (imax : ℕ) (Qt : ℝ)
    (et : ℕ) (hQt : 0 ≤ Qt)
    (X : R2 → ℝ) (γ CX ℓ' : ℝ) (hℓ : 0 < ℓ') (hγ : 1 ≤ γ) (hCX : 0 < CX)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXb : ∀ v : List (Fin 2), 1 ≤ v.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), |iteratedPartialDeriv v X y| ≤ 2 * γ + CX)
    (hdev : ∀ (k : Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv [k] X y - iteratedPartialDeriv [k] X 0| ≤ CX * ℓ')
    (hgs9 : ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ Layer.gradSq X y)
    (qt : R2 → ℝ) (hqs : ContDiff ℝ (⊤ : ℕ∞) qt)
    (hqV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (Layer.gradSq X y)⁻¹)
    (hqB : ∀ w : List (Fin 2), w.length ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (G0 lam : ℝ)
    (hE : EnvHypRing rg g ℓ' G0 lam (N * l) imax) (hlam1 : 1 ≤ lam)
    (j : ℕ) (hj : j ≤ imax) (s : ℝ) (hs : |s| = 1) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ g y / (N * l) * (qt y * (s * iteratedPartialDeriv [i] X y) -
          s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹)) ∧
    ∀ w : List (Fin 2), w.length ≤ j → ∀ y,
      |iteratedPartialDeriv w (fun y ↦ g y / (N * l) * (qt y * (s * iteratedPartialDeriv [i] X y) -
          s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹)) y| ≤
        2 ^ j * (G0 / (N * l)) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') *
          lam ^ j := by
  have hT := lemma42ring_frozen_bound_T_aux imax Qt et hQt X γ CX ℓ' hℓ hγ hCX hXs hXb
      hdev hgs9 qt hqs
    hqV hqB lam hlam1 hE.lam_ell j hj s hs i
  have hG0 := hE.G0_nonneg
  have hgt : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ g y / (N * l)) := hE.smooth.div_const _
  have hgt_eq : (fun y ↦ g y / (N * l)) = fun y ↦ (1 / (N * l)) * g y := by grind
  have hgb : ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun y ↦ g y / (N * l)) y| ≤ G0 / (N * l) * lam ^ u.length := by
    intro u hu y
    have hb := hE.bound u.length hu
    have h1 := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hb u le_rfl y
    rw [hgt_eq, Analysis.iterPartial_const_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (N * l))]
    calc 1 / (N * l) * |iteratedPartialDeriv u g y| ≤ 1 / (N * l) * (G0 * lam ^ u.length) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = G0 / (N * l) * lam ^ u.length := by ring
  have hPi : ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv [i] X) :=
    contDiff_top_iteratedPartialDeriv hXs [i]
  have hTs : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
      s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹) :=
    (hqs.mul (contDiff_const.mul hPi)).sub contDiff_const
  have hMs := hgt.mul hTs
  refine ⟨hMs, ?_⟩
  have htsM : tsupport (fun y ↦ g y / (N * l) * (qt y * (s * iteratedPartialDeriv [i] X y) -
      s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹)) ⊆
        Metric.ball (0 : R2) (3 / 2 * ℓ') := by
    refine (tsupport_mul_subset_left (f := fun y ↦ g y / (N * l))).trans ?_
    rw [hgt_eq]
    refine (tsupport_mul_subset_right (f := fun _ : R2 ↦ 1 / (N * l)) (g := g)).trans ?_
    exact hE.supp.trans (Metric.ball_subset_ball (by linarith only [hℓ]))
  intro w hw y
  by_cases hy : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ')
  · have hgs' := contDiff_infty.mp hgt
    have hTs' := contDiff_infty.mp hTs
    have hM : ∀ u v : List (Fin 2), u.length + v.length ≤ w.length →
        ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv u (fun y ↦ g y / (N * l)) z| *
          |iteratedPartialDeriv v (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
            s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹) z| ≤
          G0 / (N * l) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') * lam ^ j := by
      intro u v huv z hz
      have h1 := hgb u (by omega) z
      have h2 := hT v (by omega) z hz
      have h3 : lam ^ u.length * lam ^ v.length ≤ lam ^ j := by
        rw [← pow_add]; exact pow_le_pow_right₀ hlam1 (by omega)
      calc |iteratedPartialDeriv u (fun y ↦ g y / (N * l)) z| *
            |iteratedPartialDeriv v (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
              s * iteratedPartialDeriv [i] X 0 * (Layer.gradSq X 0)⁻¹) z|
          ≤ (G0 / (N * l) * lam ^ u.length) *
              ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' * lam ^ v.length) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = G0 / (N * l) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') *
              (lam ^ u.length * lam ^ v.length) := by ring
        _ ≤ G0 / (N * l) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') * lam ^ j :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have hsp := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod
        (Metric.ball (0 : R2) (3 / 2 * ℓ')) w _ _ _
      (hgs' w.length) (hTs' w.length) hM y hy
    refine hsp.trans ?_
    have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hw
    have h0 : 0 ≤ G0 / (N * l) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') *
        lam ^ j := by
      positivity
    nlinarith only [h2, h0]
  · rw [Layer.iteratedPartialDeriv_eq_zero_of_notMem htsM w hy, abs_zero]
    positivity

/-- The terms `a_1, ..., a_K` beyond the first contribute derivatives of order `i` at most
`K C₁ (γ + CX) ^ e₁ G0 / (N l)² (λ / (N l)) λ ^ i`. -/
private theorem lemma42ring_frozen_bound_tail_aux (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc) (imax : ℕ)
    (C₁ : ℝ) (e₁ : ℕ) (hC₁ : 0 ≤ C₁)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (G0 lam : ℝ) (hE : EnvHypRing rg g ℓ' G0 lam (N * l) imax)
    (hlam1 : 1 ≤ lam)
    (hak : ∀ j k : ℕ, j + 2 * k ≤ imax →
      Layer.cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) j (aRing rg xc N (Layer.phiL l X) g k) ≤
        ENNReal.ofReal (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)))
    (i K : ℕ) (hiK : i + 2 * K ≤ imax) :
    (ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).re) ∧
     ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).im) ∧
     tsupport (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).re) ⊆
       tsupport g ∧
     tsupport (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).im) ⊆
       tsupport g) ∧
    ∀ w : List (Fin 2), w.length ≤ i → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1),
          (aRing rg xc N (Layer.phiL l X) g k x).re) x| ≤
          K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i)) ∧
      |iteratedPartialDeriv w (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1),
          (aRing rg xc N (Layer.phiL l X) g k x).im) x| ≤
          K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i)) :=
  Layer.frozen_bound_tail_of_amp imax g (fun k ↦ aRing rg xc N (Layer.phiL l X) g k) hC₁ h.one_le_γ
          h.CX_pos h.ℓ'_pos
    hN hl hE.G0_nonneg hlam1 hE.lam_le hE.supp
    (fun k ↦ contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp k)
          hak i K hiK

/-- Leibniz bound for `ρ S` with `S` supported in the ball of radius `ℓ'` and `ρ` bounded on a
larger ball: smooth, supported in that ball, derivatives at most `2 ^ j A B`. -/
private theorem lemma42ring_frozen_bound_rhoS_aux {ρ S : R2 → ℝ} {ℓ' R A B : ℝ}
    {j : ℕ} (hℓ : 0 < ℓ')
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hS : ContDiff ℝ ∞ S)
    (hsupp : tsupport S ⊆ Metric.ball (0 : R2) ℓ')
    (hR : 3 / 2 * ℓ' ≤ R) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ w : List (Fin 2), w.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) R,
      |iteratedPartialDeriv w ρ y| ≤ A)
    (hB : ∀ w : List (Fin 2), w.length ≤ j → ∀ y, |iteratedPartialDeriv w S y| ≤ B) :
    ContDiff ℝ ∞ (fun y ↦ ρ y * S y) ∧ tsupport (fun y ↦ ρ y * S y) ⊆ Metric.ball (0 : R2) ℓ' ∧
    ∀ w : List (Fin 2), w.length ≤ j → ∀ y, |iteratedPartialDeriv w (fun y ↦ ρ y * S y) y| ≤
      2 ^ j * A * B := by
  have hts : tsupport (fun y ↦ ρ y * S y) ⊆ Metric.ball (0 : R2) ℓ' :=
    (tsupport_mul_subset_right (f := ρ) (g := S)).trans hsupp
  refine ⟨hρ.mul hS, hts, fun w hw y ↦ ?_⟩
  have hVR : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball 0 R := Metric.ball_subset_ball hR
  by_cases hy : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ')
  · exact Layer.abs_iteratedPartialDeriv_mul_le (Metric.ball (0 : R2) (3 / 2 * ℓ')) j ρ S A B hρ hS
      (fun v hv z hz ↦ hA v hv z (hVR hz)) (fun v hv z _ ↦ hB v hv z) w hw y hy
  · rw [Layer.iteratedPartialDeriv_eq_zero_of_notMem
        (hts.trans (Metric.ball_subset_ball (by linarith))) w hy, abs_zero]
    positivity

/-- Identities that write the frozen value of the packet velocity in components through
`∂_i X(0) / |∇X(0)|²`. -/
private theorem lemma42ring_frozen_bound_ident_aux (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ')
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hgs9 : ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ Layer.gradSq X y)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (qt : R2 → ℝ) (hqV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (Layer.gradSq X y)⁻¹) :
    (∀ y (P : ℝ), (rg.radN xc y)⁻¹ * (N * l * (aRing rg xc N (Layer.phiL l X) g 0 y).re) * P =
      g y / (N * l) * (qt y * P)) ∧
    (∀ y, (aRing rg xc N (Layer.phiL l X) g 0 y).im = 0) ∧
    (∀ y, (g y / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) *
      (Layer.perp ((l : ℝ) • (N • Layer.gradV X 0))) 0 =
        g y / (N * l) * ((-1) * iteratedPartialDeriv [1] X 0 * (Layer.gradSq X 0)⁻¹)) ∧
    (∀ y, (g y / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) *
      (Layer.perp ((l : ℝ) • (N • Layer.gradV X 0))) 1 =
        g y / (N * l) * (1 * iteratedPartialDeriv [0] X 0 * (Layer.gradSq X 0)⁻¹)) := by
  have hℓ := h.ℓ'_pos
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hN0 : 0 < N := by linarith only [hN]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith only [hl1]
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.mem_ball_self (by linarith only [hℓ])
  have hgs0 : 0 < Layer.gradSq X 0 := by linarith only [hgs9 0 h0S]
  have hpos := radN_pos_of_mem_ball rg xc hxc
  have hpdφ : ∀ (k : Fin 2) (y : R2), pd k (Layer.phiL l X) y = l * pd k X y := by
    intro k y
    unfold pd
    have : fderiv ℝ (Layer.phiL l X) y = (l : ℝ) • fderiv ℝ X y := by
      unfold Layer.phiL; exact fderiv_const_mul (hXd y) (l : ℝ)
    rw [this]; rfl
  have hgsφ : ∀ y, Layer.gradSq (Layer.phiL l X) y = (l : ℝ) ^ 2 * Layer.gradSq X y := by
    intro y; unfold Layer.gradSq; rw [hpdφ 0 y, hpdφ 1 y]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y P
    by_cases hg0 : g y = 0
    · change (rg.radN xc y)⁻¹ * (N * l * (((rg.radN xc y * g y : ℝ) : ℂ) /
          ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ)).re) * P = _
      rw [hg0, Complex.div_ofReal_re, Complex.ofReal_re]; simp
    · have hyT : y ∈ tsupport g := subset_tsupport _ (Function.mem_support.2 hg0)
      have hyU : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ') :=
        (hsupp.trans (Metric.ball_subset_ball (by linarith only [hℓ]))) hyT
      have hyS : y ∈ Metric.ball (0 : R2) (2 * ℓ') :=
        (hsupp.trans (Metric.ball_subset_ball (by linarith only [hℓ]))) hyT
      have hyR : y ∈ Metric.ball (0 : R2) rg.R₀ :=
        (hsupp.trans (Metric.ball_subset_ball (by linarith only [hℓR, rg.R₀_pos]))) hyT
      have hgs : 0 < Layer.gradSq X y := by linarith only [hgs9 y hyS]
      have hr := hpos y hyR
      change (rg.radN xc y)⁻¹ * (N * l * (((rg.radN xc y * g y : ℝ) : ℂ) /
          ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ)).re) * P = _
      rw [Complex.div_ofReal_re, Complex.ofReal_re, hgsφ y, hqV y hyU]
      field_simp
  · intro y
    change (((rg.radN xc y * g y : ℝ) : ℂ) /
        ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ)).im = 0
    rw [Complex.div_ofReal_im, Complex.ofReal_im]; simp
  · intro y
    have hn : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 = ((l : ℝ) * N) ^ 2 * Layer.gradSq X 0 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hN0,
        EuclideanSpace.norm_eq, mul_pow, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [Layer.gradV, e, Fin.sum_univ_two, Layer.gradSq, pd]
      ring
    rw [hn]
    simp only [Fin.isValue, Layer.perp, Layer.gradV, e, smul_add, PiLp.add_apply, PiLp.smul_apply,
        ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero,
        PiLp.single_eq_same, mul_one, zero_add, neg_smul, zero_ne_one, add_zero, PiLp.neg_apply,
        mul_neg, neg_mul, one_mul, neg_inj]
    have : iteratedPartialDeriv [1] X 0 = pd 1 X 0 := rfl
    rw [this]; field_simp
  · intro y
    have hn : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 = ((l : ℝ) * N) ^ 2 * Layer.gradSq X 0 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hN0,
        EuclideanSpace.norm_eq, mul_pow, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [Layer.gradV, e, Fin.sum_univ_two, Layer.gradSq, pd]
      ring
    rw [hn]
    simp only [Fin.isValue, Layer.perp, Layer.gradV, e, smul_add, PiLp.add_apply, PiLp.smul_apply,
        ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero,
        PiLp.single_eq_same, mul_one, zero_add, neg_smul, zero_ne_one, add_zero,
        PiLp.neg_apply, neg_zero, one_mul]
    have : iteratedPartialDeriv [0] X 0 = pd 0 X 0 := rfl
    rw [this]; field_simp

/-- The frozen packet bound on the ring: the packet velocity coefficients minus their frozen value,
`wSRing` and `wCRing`, have `C^j` norm at most `C (γ + CX) ^ e G0 / (N l) (ℓ' + λ / (N l)) λ ^ j`.
-/
theorem exists_cnormV_wS_wC_ring_le : ∀ (rg : RingGeom) (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ j K : ℕ, j + 2 * K + 1 ≤ imax →
        Layer.cnormV j (wSRing rg xc N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * (ℓ' + lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (wCRing rg xc N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * (ℓ' + lam / (N * l)) * lam ^ j)) := by
  intro rg imax
  obtain ⟨C₁, hC₁, e₁, hak⟩ := exists_cnormOnC_aRing_le rg imax
  obtain ⟨Qt, hQt, et, hqt⟩ := Layer.exists_smooth_inv_gradSq_of_bounds imax
  obtain ⟨C₂, hC₂, e₂, hsb⟩ := exists_cnormV_vParts_ring_le rg imax
  obtain ⟨Ar, hAr0, hAr⟩ := lemma42ring_frozen_bound_rw_aux rg imax
  refine ⟨2 ^ imax * (2 ^ (imax + 1) * Qt + 2000) + 2 ^ (imax + 1) * (imax + 1) ^ 2 *
      (2 ^ imax * Ar) * C₁ + C₂,
    by positivity, (et + 3) + (e₁ + 1) + e₂, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE j K hjK
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hR := rg.R₀_pos
  have hℓ1 : ℓ' ≤ 1 := h.ℓ'_le.trans (min_le_left _ _)
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb1 : 1 ≤ γ + CX := by linarith only [hγ, hCX]
  have hN0 : 0 < N := by linarith only [hN]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < N * l := by nlinarith only [hN0, hl1]
  have hG0 := hE.G0_nonneg
  have hlam1 : 1 ≤ lam := by
    have hlampos : 0 < lam := lt_of_lt_of_le (inv_pos.2 rg.r₀_pos) hE.r0inv_le_lam
    nlinarith only [hE.lam_ell, hℓ1, hlampos, hℓ]
  have hlam0 : 0 ≤ lam := by linarith only [hlam1]
  have hq0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 hNl.le
  have hjI : (j : ℝ) + 1 ≤ imax + 1 := by exact_mod_cast (by omega : j + 1 ≤ imax + 1)
  have hKI : (K : ℝ) ≤ imax + 1 := by exact_mod_cast (by omega : K ≤ imax + 1)
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hXs, hXb, hdev, hgs9⟩ := phaseRegimeRing_bounds rg X M γ CX ℓ' h
  obtain ⟨qt, hqs, hqV, hqB⟩ := hqt X γ CX ℓ' hℓ hγ hCX hXs hXb hgs9
  obtain ⟨ρ, hρs, hρV, hρD⟩ := exists_smooth_inv_radN rg xc hxc
  have hρB : ∀ w : List (Fin 2), w.length ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (3 / 4 * rg.R₀),
      |iteratedPartialDeriv w ρ y| ≤ Ar := by
    intro w hw y hy
    rw [hρD w y hy]
    exact hAr xc hxc w hw y (Metric.ball_subset_ball (by linarith only [hR]) hy)
  have hM := fun (s : ℝ) (hs : |s| = 1) (i : Fin 2) ↦
    lemma42ring_frozen_bound_M_aux rg imax Qt et hQt X γ CX ℓ' hℓ hγ hCX hXs hXb hdev
      hgs9 qt hqs hqV hqB
      N hN l hl g G0 lam hE hlam1 j (by omega) s hs i
  have hak' := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE
  obtain ⟨⟨hreS, himS, hreT, himT⟩, htail⟩ :=
    lemma42ring_frozen_bound_tail_aux rg xc hxc imax C₁ e₁ hC₁
    X M γ CX ℓ' h N hN l hl g G0 lam hE hlam1 hak' j K (by omega)
  obtain ⟨-, -, hsbQS, hsbQC⟩ := hsb xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE j K hjK
  obtain ⟨hI1, hI0, hF0, hF1⟩ :=
    lemma42ring_frozen_bound_ident_aux rg xc hxc X M γ CX ℓ' h hXs hgs9 N hN l hl g
    hE.supp qt hqV
  obtain ⟨hAKre, hAKim, hAKreT, hAKimT, hAKre_sum, hAKim_sum⟩ :=
    contDiff_ARing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp K
  have hsplit_re : ∀ y, (ARing rg xc N (Layer.phiL l X) g K y).re =
      (aRing rg xc N (Layer.phiL l X) g 0 y).re +
        ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k y).re := by
    intro y
    have := congrFun hAKre_sum y
    rw [this, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K)]
  have hsplit_im : ∀ y, (ARing rg xc N (Layer.phiL l X) g K y).im =
      ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k y).im := by
    intro y
    have := congrFun hAKim_sum y
    rw [this, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K), hI0 y, zero_add]
  have hρrep : ∀ F : R2 → ℝ, tsupport F ⊆ tsupport g → ∀ y, (rg.radN xc y)⁻¹ * F y = ρ y * F y := by
    intro F hF y
    by_cases hFy : F y = 0
    · rw [hFy, mul_zero, mul_zero]
    · have hyT : y ∈ tsupport g := hF (subset_tsupport _ (Function.mem_support.2 hFy))
      have hy : y ∈ Metric.ball (0 : R2) (3 / 4 * rg.R₀) :=
        (hE.supp.trans (Metric.ball_subset_ball (by linarith only [hℓR, hR]))) hyT
      rw [hρV y hy]
  have hBT0 : 0 ≤ (K : ℝ) *
      (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ j)) := by
    positivity
  have h32R : 3 / 2 * ℓ' ≤ 3 / 4 * rg.R₀ := by linarith only [hℓR]
  obtain ⟨hρreS, hρreT, hρreB⟩ :=
    lemma42ring_frozen_bound_rhoS_aux hℓ hρs hreS (hreT.trans hE.supp) h32R hAr0 hBT0
    (fun w hw y hy ↦ hρB w (by omega) y hy) (fun w hw x ↦ (htail w hw x).1)
  obtain ⟨hρimS, hρimT, hρimB⟩ :=
    lemma42ring_frozen_bound_rhoS_aux hℓ hρs himS (himT.trans hE.supp) h32R hAr0 hBT0
    (fun w hw y hy ↦ hρB w (by omega) y hy) (fun w hw x ↦ (htail w hw x).2)
  have hRB0 : 0 ≤ 2 ^ j * Ar *
      ((K : ℝ) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ j))) := by
    positivity
  have hRre := fun (s : ℝ) (hs : |s| = 1) (i : Fin 2) ↦
    Layer.cnorm_mul_pd_phase_le X γ CX ℓ' hγ hCX hXs hXb hρreS hρreT hRB0
      hρreB (N * l) s hs i
  have hRim := fun (s : ℝ) (hs : |s| = 1) (i : Fin 2) ↦
    Layer.cnorm_mul_pd_phase_le X γ CX ℓ' hγ hCX hXs hXb hρimS hρimT hRB0
      hρimB (N * l) s hs i
  have habs : |N * l| = N * l := abs_of_pos hNl
  have hs1 : |(1 : ℝ)| = 1 := abs_one
  have hsm1 : |(-1 : ℝ)| = 1 := by norm_num
  have hpd : ∀ (i : Fin 2) (f : R2 → ℝ) (x : R2), pd i f x = iteratedPartialDeriv [i] f x :=
    fun _ _ _ ↦ rfl
  have hdT : ∀ (k : Fin 2) (F : R2 → ℝ), tsupport F ⊆ tsupport g →
      tsupport (iteratedPartialDeriv [k] F) ⊆ tsupport g :=
    fun k F hF ↦ (tsupport_iteratedPartialDeriv_subset [k] _).trans hF
  have eQS0 : (fun x ↦ vPerpSRing rg xc N l X g K x 0) = fun x ↦
      ρ x * ((-1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦
        (ARing rg xc N (Layer.phiL l X) g K y).im) x) := by
    funext x; unfold vPerpSRing perpGrad; simp only [Fin.isValue, hpd, e, neg_smul, smul_add,
        smul_neg, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
        mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero,
        neg_mul, one_mul, mul_neg, neg_inj, mul_eq_mul_right_iff]
    exact or_iff_not_imp_right.2 fun hz ↦ mul_right_cancel₀ hz (hρrep _ (hdT 1 _ hAKimT) x)
  have eQS1 : (fun x ↦ vPerpSRing rg xc N l X g K x 1) = fun x ↦
      ρ x * ((1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦
        (ARing rg xc N (Layer.phiL l X) g K y).im) x) := by
    funext x; unfold vPerpSRing perpGrad; simp only [Fin.isValue, hpd, e, neg_smul, smul_add,
        smul_neg, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, ne_eq, one_ne_zero,
        not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, neg_zero,
        PiLp.single_eq_same, mul_one, zero_add, one_mul, mul_eq_mul_right_iff]
    exact or_iff_not_imp_right.2 fun hz ↦ mul_right_cancel₀ hz (hρrep _ (hdT 0 _ hAKimT) x)
  have eQC0 : (fun x ↦ vPerpCRing rg xc N l X g K x 0) = fun x ↦
      ρ x * ((1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦
        (ARing rg xc N (Layer.phiL l X) g K y).re) x) := by
    funext x; unfold vPerpCRing perpGrad; simp only [Fin.isValue, hpd, e, neg_smul, smul_add,
        smul_neg, neg_add_rev, neg_neg, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, ne_eq,
        zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, neg_zero,
        PiLp.single_eq_same, mul_one, zero_add, one_mul, mul_eq_mul_right_iff]
    exact or_iff_not_imp_right.2 fun hz ↦ mul_right_cancel₀ hz (hρrep _ (hdT 1 _ hAKreT) x)
  have eQC1 : (fun x ↦ vPerpCRing rg xc N l X g K x 1) = fun x ↦
      ρ x * ((-1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦
        (ARing rg xc N (Layer.phiL l X) g K y).re) x) := by
    funext x; unfold vPerpCRing perpGrad; simp only [Fin.isValue, hpd, e, neg_smul, smul_add,
        smul_neg, neg_add_rev, neg_neg, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, one_ne_zero, not_false_eq_true,
        PiLp.single_eq_of_ne, mul_zero, add_zero, neg_mul, one_mul, mul_neg, neg_inj,
        mul_eq_mul_right_iff]
    exact or_iff_not_imp_right.2 fun hz ↦ mul_right_cancel₀ hz (hρrep _ (hdT 0 _ hAKreT) x)
  have hQS0s : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ vPerpSRing rg xc N l X g K x 0) := by
    rw [eQS0]; exact hρs.mul (contDiff_const.mul (contDiff_top_iteratedPartialDeriv hAKim [1]))
  have hQS1s : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ vPerpSRing rg xc N l X g K x 1) := by
    rw [eQS1]; exact hρs.mul (contDiff_const.mul (contDiff_top_iteratedPartialDeriv hAKim [0]))
  have hQC0s : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ vPerpCRing rg xc N l X g K x 0) := by
    rw [eQC0]; exact hρs.mul (contDiff_const.mul (contDiff_top_iteratedPartialDeriv hAKre [1]))
  have hQC1s : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ vPerpCRing rg xc N l X g K x 1) := by
    rw [eQC1]; exact hρs.mul (contDiff_const.mul (contDiff_top_iteratedPartialDeriv hAKre [0]))
  have hBQ0 : 0 ≤ C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j) := by positivity
  have hQS0 : Analysis.cnorm j (fun x ↦ vPerpSRing rg xc N l X g K x 0) ≤
      ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
    have := hsbQS; unfold Layer.cnormV at this; exact le_trans (le_max_left _ _) this
  have hQS1 : Analysis.cnorm j (fun x ↦ vPerpSRing rg xc N l X g K x 1) ≤
      ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
    have := hsbQS; unfold Layer.cnormV at this; exact le_trans (le_max_right _ _) this
  have hQC0 : Analysis.cnorm j (fun x ↦ vPerpCRing rg xc N l X g K x 0) ≤
      ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
    have := hsbQC; unfold Layer.cnormV at this; exact le_trans (le_max_left _ _) this
  have hQC1 : Analysis.cnorm j (fun x ↦ vPerpCRing rg xc N l X g K x 1) ≤
      ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
    have := hsbQC; unfold Layer.cnormV at this; exact le_trans (le_max_right _ _) this
  have hpg0 : ∀ y, (perpGrad X y) 0 = (-1) * iteratedPartialDeriv [1] X y := by
    intro y; unfold perpGrad; simp [e, hpd]
  have hpg1 : ∀ y, (perpGrad X y) 1 = 1 * iteratedPartialDeriv [0] X y := by
    intro y; unfold perpGrad; simp [e, hpd]
  have eWS0 : (fun y ↦ wSRing rg xc N l X g K y 0) = fun y ↦
      g y / (N * l) * (qt y * ((-1) * iteratedPartialDeriv [1] X y) -
        (-1) * iteratedPartialDeriv [1] X 0 * (Layer.gradSq X 0)⁻¹) +
      ((N * l * (ρ y * ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k y).re)) *
          ((-1) * iteratedPartialDeriv [1] X y) + vPerpSRing rg xc N l X g K y 0) := by
    funext y
    unfold wSRing vSRing vParSRing
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg0, hsplit_re y, hF0 y]
    linear_combination hI1 y ((-1) * iteratedPartialDeriv [1] X y) +
      (N * l * ((-1) * iteratedPartialDeriv [1] X y)) * hρrep _ hreT y
  have eWS1 : (fun y ↦ wSRing rg xc N l X g K y 1) = fun y ↦
      g y / (N * l) * (qt y * (1 * iteratedPartialDeriv [0] X y) -
        1 * iteratedPartialDeriv [0] X 0 * (Layer.gradSq X 0)⁻¹) +
      ((N * l * (ρ y * ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k y).re)) *
          (1 * iteratedPartialDeriv [0] X y) + vPerpSRing rg xc N l X g K y 1) := by
    funext y
    unfold wSRing vSRing vParSRing
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg1, hsplit_re y, hF1 y]
    linear_combination hI1 y (1 * iteratedPartialDeriv [0] X y) +
      (N * l * (1 * iteratedPartialDeriv [0] X y)) * hρrep _ hreT y
  have eWC0 : (fun y ↦ wCRing rg xc N l X g K y 0) = fun y ↦
      (N * l * (ρ y * ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k y).im)) *
          ((-1) * iteratedPartialDeriv [1] X y) + vPerpCRing rg xc N l X g K y 0 := by
    funext y
    unfold wCRing vCRing vParCRing
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg0, hsplit_im y]
    linear_combination (N * l * ((-1) * iteratedPartialDeriv [1] X y)) * hρrep _ himT y
  have eWC1 : (fun y ↦ wCRing rg xc N l X g K y 1) = fun y ↦
      (N * l * (ρ y * ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k y).im)) *
          (1 * iteratedPartialDeriv [0] X y) + vPerpCRing rg xc N l X g K y 1 := by
    funext y
    unfold wCRing vCRing vParCRing
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg1, hsplit_im y]
    linear_combination (N * l * (1 * iteratedPartialDeriv [0] X y)) * hρrep _ himT y
  have hZ0 : 0 ≤ G0 / (N * l) * lam ^ j := by positivity
  have ha : 2 ^ j * (G0 / (N * l)) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') *
      lam ^ j ≤
      (2 ^ imax * (2 ^ (imax + 1) * Qt + 2000)) * (γ + CX) ^ (et + 3) *
        (G0 / (N * l) * lam ^ j) * ℓ' := by
    have h0 : 0 ≤ (G0 / (N * l)) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') *
        lam ^ j := by
      positivity
    have := mul_le_mul_of_nonneg_right h2j h0
    calc 2 ^ j * (G0 / (N * l)) *
          ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') * lam ^ j
        = 2 ^ j * ((G0 / (N * l)) *
          ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') * lam ^ j) := by
          ring
      _ ≤ 2 ^ imax * ((G0 / (N * l)) *
          ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ') * lam ^ j) :=
          this
      _ = _ := by ring
  have hb : 2 ^ j * (2 * γ + CX) * ((j + 1) * (|N * l| *
      (2 ^ j * Ar * (K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ j)))))) ≤
      (2 ^ (imax + 1) * (imax + 1) ^ 2 * (2 ^ imax * Ar) * C₁) * (γ + CX) ^ (e₁ + 1) *
        (G0 / (N * l) * lam ^ j) *
        (lam / (N * l)) := by
    rw [habs]
    have e1 : 2 ^ j * (2 * γ + CX) * ((j + 1) * (N * l *
        (2 ^ j * Ar *
          (K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ j)))))) =
        (2 ^ j * (j + 1) * K) * (2 ^ j * Ar) * ((2 * γ + CX) * (γ + CX) ^ e₁) *
          (C₁ * (G0 / (N * l) * lam ^ j) * (lam / (N * l))) := by
      field_simp
    have e2 : (2 ^ (imax + 1) * (imax + 1) ^ 2 * (2 ^ imax * Ar) * C₁) * (γ + CX) ^ (e₁ + 1) *
        (G0 / (N * l) * lam ^ j) * (lam / (N * l)) =
        (2 ^ imax * (imax + 1) * (imax + 1)) * (2 ^ imax * Ar) * ((2 * (γ + CX)) * (γ + CX) ^ e₁) *
          (C₁ * (G0 / (N * l) * lam ^ j) * (lam / (N * l))) := by ring
    rw [e1, e2]
    have hA : (2 : ℝ) ^ j * (j + 1) * K ≤ 2 ^ imax * (imax + 1) * (imax + 1) :=
      mul_le_mul (mul_le_mul h2j hjI (by positivity) (by positivity)) hKI (by positivity)
        (by positivity)
    have hA2 : (2 : ℝ) ^ j * Ar ≤ 2 ^ imax * Ar := mul_le_mul_of_nonneg_right h2j hAr0
    have hB : (2 * γ + CX) * (γ + CX) ^ e₁ ≤ (2 * (γ + CX)) * (γ + CX) ^ e₁ :=
      mul_le_mul_of_nonneg_right (by linarith only [hCX]) (by positivity)
    have hCc : 0 ≤ C₁ * (G0 / (N * l) * lam ^ j) * (lam / (N * l)) := by positivity
    have hB0' : 0 ≤ (2 * γ + CX) * (γ + CX) ^ e₁ := by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul hA hA2 (by positivity) (by positivity)) hB
        hB0' (by positivity))
      le_rfl hCc (by positivity)
  have hc : C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j) ≤
      C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j) * (lam / (N * l)) := by linarith
  have hPM : (γ + CX) ^ (et + 3) ≤ (γ + CX) ^ ((et + 3) + (e₁ + 1) + e₂) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hPR : (γ + CX) ^ (e₁ + 1) ≤ (γ + CX) ^ ((et + 3) + (e₁ + 1) + e₂) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hP2 : (γ + CX) ^ e₂ ≤ (γ + CX) ^ ((et + 3) + (e₁ + 1) + e₂) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hfinS :=
    Layer.three_bounds_add_le
        (by positivity : (0 : ℝ) ≤ 2 ^ imax * (2 ^ (imax + 1) * Qt + 2000))
    (by positivity : (0 : ℝ) ≤ 2 ^ (imax + 1) * (imax + 1) ^ 2 * (2 ^ imax * Ar) * C₁)
      hC₂ hZ0 hℓ.le hq0
    hPM hPR hP2 (by positivity) ha hb hc
  have ha' : (0 : ℝ) ≤ (2 ^ imax * (2 ^ (imax + 1) * Qt + 2000)) * (γ + CX) ^ (et + 3) *
      (G0 / (N * l) * lam ^ j) * ℓ' := by positivity
  have hfinC :=
    Layer.three_bounds_add_le
        (by positivity : (0 : ℝ) ≤ 2 ^ imax * (2 ^ (imax + 1) * Qt + 2000))
    (by positivity : (0 : ℝ) ≤ 2 ^ (imax + 1) * (imax + 1) ^ 2 * (2 ^ imax * Ar) * C₁)
      hC₂ hZ0 hℓ.le hq0
    hPM hPR hP2 (by positivity) ha' hb hc
  rw [zero_add] at hfinC
  have hRb0 : 0 ≤ 2 ^ j * (2 * γ + CX) * ((j + 1) * (|N * l| *
      (2 ^ j * Ar *
        (K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ j)))))) := by
    have : 0 ≤ 2 * γ + CX := by linarith only [hγ, hCX]
    positivity
  have hS0 := Layer.cnorm_add_add_le (hM (-1) hsm1 1).1 (hRre (-1) hsm1 1).1 hQS0s
    (hM (-1) hsm1 1).2 hRb0 (hRre (-1) hsm1 1).2 hBQ0 hQS0
  have hS1 := Layer.cnorm_add_add_le (hM 1 hs1 0).1 (hRre 1 hs1 0).1 hQS1s
    (hM 1 hs1 0).2 hRb0 (hRre 1 hs1 0).2 hBQ0 hQS1
  have hC0 := Layer.cnorm_add_le_ofReal (hRim (-1) hsm1 1).1 hQC0s hRb0 hBQ0
      (hRim (-1) hsm1 1).2 hQC0
  have hC1 := Layer.cnorm_add_le_ofReal (hRim 1 hs1 0).1 hQC1s hRb0 hBQ0
      (hRim 1 hs1 0).2 hQC1
  unfold Layer.cnormV
  rw [eWS0, eWS1, eWC0, eWC1]
  refine ⟨max_le (hS0.trans (ENNReal.ofReal_le_ofReal ?_))
      (hS1.trans (ENNReal.ofReal_le_ofReal ?_)),
    max_le (hC0.trans (ENNReal.ofReal_le_ofReal ?_)) (hC1.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  · exact hfinS.trans (le_of_eq (by ring))
  · exact hfinS.trans (le_of_eq (by ring))
  · exact hfinC.trans (le_of_eq (by ring))
  · exact hfinC.trans (le_of_eq (by ring))

end Layer
end Ring
end EulerBlowup
