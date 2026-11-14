/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.Evolution.PDE.GrowingRow.NodeOffset

/-!
# Row 13 for the growing layer

We prove row 13 for the growing child layer at every frequency above a threshold
(`row13_growing_ring`). The offset of the child node solves an equation driven by the older
velocities (`row13_growing_ring_s_lit3_4_aux_dODE`), its phase offset grows at most linearly
(`row13_growing_ring_s_lit3_4_aux_phase`), and the errors accumulated over the era fit under the
gauge bounds (`row13_growing_ring_s_lit3_4_aux_ledger`). The Grönwall bounds and the growth of the
offset are in `EulerBlowup.Evolution.PDE.GrowingRow.NodeOffset`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Equation of the offset of the child node:
`(x_{k+1} - x_c)' = Vlt(x_{k+1} - x_c) - Vlt(0) + v_St(0) - w_{k+1} u_{k+1}(0)` when the older
layers have full centre weight. -/
private theorem row13_growing_ring_s_lit3_4_aux_dODE {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (k : ℕ) (s : ℝ) (hkin : T.NodeKinematics k s) (htk : T.pl.tIn (k + 1) = T.pl.t k)
    (ht0 : 0 ≤ T.pl.t k)
    (hord : ∀ m, m ≤ k → T.pl.tIn m ≤ T.pl.t k)
    (hcw : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) s, T.cwt m u = 1) :
    ∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt (T.nodeRel (k + 1))
      (T.Vlt (k + 1) u (T.nodeRel (k + 1) u) - T.Vlt (k + 1) u 0 + T.vStS u 0 -
        T.cwt (k + 1) u • T.pl.uL (k + 1) u 0) (Icc (T.pl.t k) s) u := by
  intro u hu
  have hn := hkin.nodes (k + 1) le_rfl u (by rw [htk]; exact hu) (ht0.trans hu.1)
  rw [htk] at hn
  have hc := (hkin.centre u ⟨ht0.trans hu.1, hu.2⟩).mono (Icc_subset_Icc_left ht0)
  have hsum : (∑ m ∈ Finset.range (k + 2), if T.pl.tIn m ≤
      u then T.cwt m u • T.pl.uL m u 0 else 0) =
      T.Vlt (k + 1) u 0 - T.vStS u 0 + T.cwt (k + 1) u • T.pl.uL (k + 1) u 0 := by
    have hg : ∀ m ∈ Finset.range (k + 1),
        (if T.pl.tIn m ≤ u then T.cwt m u • T.pl.uL m u 0 else 0) = T.pl.uL m u 0 := by
      intro m hm
      have hm' : m ≤ k := by have := Finset.mem_range.mp hm; omega
      have hin : T.pl.tIn m ≤ u := (hord m hm').trans hu.1
      have hw1 : T.cwt m u = 1 := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0]; unfold Tower.TowerData.cwt; simp
        · exact hcw m hpos hm' u hu
      rw [ite_eq_left hin, hw1, one_smul]
    have hlast : (if T.pl.tIn (k + 1) ≤ u then T.cwt (k + 1) u • T.pl.uL (k + 1) u 0 else 0) =
        T.cwt (k + 1) u • T.pl.uL (k + 1) u 0 := by
      grind
    rw [Finset.sum_range_succ, hlast, Finset.sum_congr rfl hg]
    unfold Tower.TowerData.Vlt
    abel
  have h := hn.sub hc
  rw [hsum] at h
  have hfun : (T.node (k + 1) - T.xc) = T.nodeRel (k + 1) := by funext t; rfl
  rw [hfun] at h
  refine h.congr_deriv ?_
  abel

/-- `(log x)^b x^(-a) ≤ δ` for `x ≥ ((2b/a)^b/δ)^(2/a)`. -/
private theorem row13_growing_ring_s_lit3_4_aux_polylog (a b δ x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hx1 : 1 ≤ x)
    (hx : ((2 * b / a) ^ b / δ) ^ (2 / a) ≤ x) : Real.log x ^ b * x ^ (-a) ≤ δ := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  set ε := a / (2 * b) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hε0
  have h2 : Real.log x ^ b ≤ (x ^ ε / ε) ^ b := Real.rpow_le_rpow hlog0 h1 hb.le
  have h3 : (x ^ ε / ε) ^ b = x ^ (a / 2) * (2 * b / a) ^ b := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
    have : ε * b = a / 2 := by rw [hε]; field_simp
    rw [this]
    congr 1
    rw [hε, inv_div]
  have h4 : (2 * b / a) ^ b / δ ≤ x ^ (a / 2) := by
    have hq0 : 0 ≤ (2 * b / a) ^ b / δ := by positivity
    have := Real.rpow_le_rpow (by positivity) hx (by positivity : (0 : ℝ) ≤ a / 2)
    rwa [← Real.rpow_mul hq0, show 2 / a * (a / 2) = 1 from by field_simp, Real.rpow_one] at this
  have hxna : x ^ (-a) = (x ^ (a / 2))⁻¹ * (x ^ (a / 2))⁻¹ := by cas
  calc Real.log x ^ b * x ^ (-a) ≤ (x ^ (a / 2) * (2 * b / a) ^ b) * x ^ (-a) := by nlinarith
    _ = (2 * b / a) ^ b * (x ^ (a / 2))⁻¹ := by rw [hxna]; field_simp
    _ ≤ (2 * b / a) ^ b * (((2 * b / a) ^ b / δ))⁻¹ := by
        gcongr
    _ = δ := by field_simp

/-- Phase offset bound for the child node: `|⟪ξ, d⟫|` grows at most like `(M₁ G₂ R² + ε_w)(u -
a)`. -/
private theorem row13_growing_ring_s_lit3_4_aux_phase {a b : ℝ} {d ξ ξd w : ℝ → R2}
    {Vf : ℝ → R2 → R2}
    (R G₂ M₁ εw : ℝ)
    (hR : 0 ≤ R) (hG₂ : 0 ≤ G₂) (hM₁ : 0 ≤ M₁)
    (hd : ∀ u ∈ Icc a b, HasDerivWithinAt d (Vf u (d u) - Vf u 0 - w u) (Icc a b) u) (hd0 : d a = 0)
    (hbar : ∀ u ∈ Icc a b, ‖d u‖ ≤ R)
    (hV : ∀ u ∈ Icc a b, ∀ x ∈ Metric.closedBall (0 : R2) (2 * R),
      DifferentiableAt ℝ (Vf u) x ∧ DifferentiableAt ℝ (fderiv ℝ (Vf u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (Vf u)) x‖ ≤ G₂)
    (hξ : ∀ u ∈ Icc a b, HasDerivWithinAt ξ (ξd u) (Icc a b) u)
    (hξd : ∀ u ∈ Icc a b, ∀ v : R2, inner ℝ (ξd u) v = -inner ℝ (ξ u) (fderiv ℝ (Vf u) (d u) v))
    (hξM : ∀ u ∈ Icc a b, ‖ξ u‖ ≤ M₁) (hw : ∀ u ∈ Icc a b, |inner ℝ (ξ u) (w u)| ≤ εw) :
    ∀ u ∈ Icc a b, |inner ℝ (ξ u) (d u)| ≤ (M₁ * (G₂ * R ^ 2) + εw) * (u - a) := by
  have hφd : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u ↦ inner ℝ (ξ u) (d u))
      (-inner ℝ (ξ u) (Vf u 0 - Vf u (d u) - fderiv ℝ (Vf u) (d u) (0 - d u)) - inner ℝ (ξ u) (w u))
        (Icc a b) u := by
    intro u hu
    refine ((hξ u hu).inner ℝ (hd u hu)).congr_deriv ?_
    rw [hξd u hu]
    simp only [inner_sub_right, map_sub, map_zero, inner_zero_right]
    ring
  have hbound : ∀ u ∈ Ico a b,
      ‖-inner ℝ (ξ u) (Vf u 0 - Vf u (d u) - fderiv ℝ (Vf u) (d u) (0 - d u)) -
      inner ℝ (ξ u) (w u)‖ ≤ M₁ * (G₂ * R ^ 2) + εw := by
    intro u hu
    have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.le⟩
    have hdu := hbar u hu'
    have hseg : ∀ z ∈ segment ℝ (d u) (0 : R2), z ∈ Metric.closedBall (0 : R2) (2 * R) := by
      intro z hz
      refine (convex_closedBall (0 : R2) (2 * R)).segment_subset ?_ ?_ hz
      · rw [Metric.mem_closedBall, dist_zero_right]; linarith
      · rw [Metric.mem_closedBall, dist_self]; linarith
    have h1 : ‖Vf u 0 - Vf u (d u) - fderiv ℝ (Vf u) (d u) (0 - d u)‖ ≤ G₂ * R ^ 2 := by
      have h := row11_Lnode_ring_s_cyl_0_aux_taylor2 (Vf u) (d u) 0 G₂ (fun z hz ↦
          hV u hu' z (hseg z hz))
      have hn : ‖(0 : R2) - d u‖ ≤ R := by rw [zero_sub, norm_neg]; exact hdu
      calc ‖Vf u 0 - Vf u (d u) - fderiv ℝ (Vf u) (d u) (0 - d u)‖ ≤ G₂ * ‖(0 : R2) - d u‖ ^ 2 := h
        _ ≤ G₂ * R ^ 2 := by gcongr
    have e1 : |inner ℝ (ξ u) (Vf u 0 - Vf u (d u) - fderiv ℝ (Vf u) (d u) (0 - d u))| ≤
        M₁ * (G₂ * R ^ 2) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hξM u hu') h1 (norm_nonneg _) hM₁)
    rw [Real.norm_eq_abs]
    calc |-inner ℝ (ξ u) (Vf u 0 - Vf u (d u) - fderiv ℝ (Vf u) (d u) (0 - d u)) -
          inner ℝ (ξ u) (w u)|
        ≤ |-inner ℝ (ξ u) (Vf u 0 - Vf u (d u) - fderiv ℝ (Vf u) (d u) (0 - d u))| +
          |inner ℝ (ξ u) (w u)| := abs_sub _ _
      _ ≤ M₁ * (G₂ * R ^ 2) + εw := by rw [abs_neg]; exact add_le_add e1 (hw u hu')
  intro u hu
  have hG := norm_image_sub_le_of_norm_deriv_le_segment' hφd hbound u hu
  simp only [hd0, inner_zero_right, sub_zero, Real.norm_eq_abs] at hG
  exact hG

/-- Gauge bookkeeping of the phase offset: the accumulated terms are at most `N^(-1+β) ℓ^(Cg)` when
`a + 2c + 4 ≤ Cg`. -/
private theorem row13_growing_ring_s_lit3_4_aux_phase_book0 (N ℓ β γr A a c q₀ Rad Lip X era Cg : ℝ)
    (hN1 : 1 ≤ N) (hℓ1 : 1 ≤ ℓ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80) (hA : 0 ≤ A)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hγr0 : 0 ≤ γr) (hγrc : γr ≤ ℓ ^ c) (hq₀ : 0 ≤ q₀) (hq₀γ : q₀ ≤ γr)
    (hRad : Rad = N ^ (-2 + 9 / 4 * β)) (hLip0 : 0 ≤ Lip)
    (hLiple : Lip ≤ γr * (A * ℓ ^ a) * N ^ (-(1 / 2 : ℝ)))
    (hX : X ≤ (A * ℓ ^ a) * (N ^ (β / 2) * γr) * N ^ (-2 + β / 2)) (hera0 : 0 ≤ era)
    (hera : era ≤ 2)
    (hpoly : ℓ ^ (1 + 4 * c + a) * N ^ (-(1 / 2 : ℝ)) ≤ 1 / (4 * (64 + 8 * A)))
    (hℓbig : 8 * (A + 1) ≤ ℓ)
    (hCg : a + 2 * c + 4 ≤ Cg) :
    (N * q₀ * (8 * γr ^ 3 * Rad ^ 2 + Lip * Rad) + N * q₀ * X) * era ≤ N ^ (-1 + β) * ℓ ^ Cg := by
  have hN0 : 0 < N := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hNpow : ∀ x y : ℝ, x ≤ y → N ^ x ≤ N ^ y :=
    fun x y h ↦ Real.rpow_le_rpow_of_exponent_le hN1 h
  have hℓpow : ∀ x y : ℝ, x ≤ y → ℓ ^ x ≤ ℓ ^ y :=
    fun x y h ↦ Real.rpow_le_rpow_of_exponent_le hℓ1 h
  set Pa := A * ℓ ^ a with hPadef
  have hRad0 : 0 ≤ Rad := by rw [hRad]; positivity
  set X' := Pa * (N ^ (β / 2) * γr) * N ^ (-2 + β / 2) with hX'def
  set b₁ := 1 + 4 * c + a with hb₁
  have hRad2 : Rad ^ 2 = N ^ (-4 + 9 / 2 * β) := by
    rw [sq, hRad, ← Real.rpow_add hN0]; congr 1; ring
  have hγ4 : γr * γr ^ 3 ≤ ℓ ^ b₁ := by
    have h3 : (ℓ ^ c) ^ 3 = ℓ ^ (3 * c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; congr 1; push_cast; ring
    calc γr * γr ^ 3 ≤ ℓ ^ c * (ℓ ^ c) ^ 3 := by gcongr
      _ = ℓ ^ (c + 3 * c) := by rw [h3, ← Real.rpow_add hℓ0]
      _ ≤ ℓ ^ b₁ := hℓpow _ _ (by rw [hb₁]; linarith)
  have hTa : N * γr * (8 * γr ^ 3 * Rad ^ 2) * 2 ≤ (1 / 16) * N ^ (-1 + β) := by
    have h2 : N * N ^ (-4 + 9 / 2 * β) ≤ N ^ (-(1 / 2 : ℝ)) * N ^ (-1 + β) := by
      rw [← Real.rpow_one_add' hN0.le (by linarith), ← Real.rpow_add hN0]; exact hNpow _
          _ (by linarith)
    have h64 : 16 * (1 / (4 * (64 + 8 * A))) ≤ 1 / 16 := by
      have h256 : (256 : ℝ) ≤ 4 * (64 + 8 * A) := by linarith
      calc 16 * (1 / (4 * (64 + 8 * A))) = 16 / (4 * (64 + 8 * A)) := by ring
        _ ≤ 16 / 256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h256
        _ = 1 / 16 := by norm_num
    calc N * γr * (8 * γr ^ 3 * Rad ^ 2) * 2 = 16 * (γr * γr ^ 3) * (N * Rad ^ 2) := by ring
      _ ≤ 16 * ℓ ^ b₁ * (N ^ (-(1 / 2 : ℝ)) * N ^ (-1 + β)) := by rw [hRad2]; gcongr
      _ = 16 * (ℓ ^ b₁ * N ^ (-(1 / 2 : ℝ))) * N ^ (-1 + β) := by ring
      _ ≤ 16 * (1 / (4 * (64 + 8 * A))) * N ^ (-1 + β) := by gcongr
      _ ≤ (1 / 16) * N ^ (-1 + β) := mul_le_mul_of_nonneg_right h64 (by positivity)
  have hTb : N * γr * (Lip * Rad) * 2 ≤ 2 * Pa * ℓ ^ (2 * c) * N ^ (-1 + β) := by
    have e1 : ℓ ^ c * ℓ ^ c = ℓ ^ (2 * c) := by rw [← Real.rpow_add hℓ0]; ring_nf
    have e2 : N * N ^ (-(1 / 2 : ℝ)) * N ^ (-2 + 9 / 4 * β) = N ^ (-(3 / 2 : ℝ) + 9 / 4 * β) := by
      rw [← Real.rpow_one_add' hN0.le (by norm_num), ← Real.rpow_add hN0]; ring_nf
    calc N * γr * (Lip * Rad) * 2 ≤ N * ℓ ^ c * ((ℓ ^ c * Pa * N ^ (-(1 / 2 : ℝ))) * Rad) * 2 := by
          gcongr; exact hLiple.trans (by gcongr)
      _ = 2 * Pa * (ℓ ^ c * ℓ ^ c) * (N * N ^ (-(1 / 2 : ℝ)) * N ^ (-2 + 9 / 4 * β)) := by
        rw [hRad]; ring
      _ = 2 * Pa * ℓ ^ (2 * c) * N ^ (-(3 / 2 : ℝ) + 9 / 4 * β) := by rw [e1, e2]
      _ ≤ 2 * Pa * ℓ ^ (2 * c) * N ^ (-1 + β) :=
          mul_le_mul_of_nonneg_left (hNpow _ _ (by linarith)) (by positivity)
  have hTc : N * γr * X' * 2 ≤ 2 * Pa * ℓ ^ (2 * c) * N ^ (-1 + β) := by
    have e1 : ℓ ^ c * ℓ ^ c = ℓ ^ (2 * c) := by rw [← Real.rpow_add hℓ0]; ring_nf
    have e2 : N * (N ^ (β / 2) * N ^ (-2 + β / 2)) = N ^ (-1 + β) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_one_add' hN0.le (by linarith)]; ring_nf
    calc N * γr * X' * 2 ≤ N * ℓ ^ c * (Pa * (N ^ (β / 2) * ℓ ^ c) * N ^ (-2 + β / 2)) *
          2 := by rw [hX'def]; gcongr
      _ = 2 * Pa * (ℓ ^ c * ℓ ^ c) * (N * (N ^ (β / 2) * N ^ (-2 + β / 2))) := by ring
      _ = 2 * Pa * ℓ ^ (2 * c) * N ^ (-1 + β) := by rw [e1, e2]
  have hcoll : (1 / 16) + 4 * Pa * ℓ ^ (2 * c) ≤ ℓ ^ Cg := by
    have h4 : 4 * A ≤ ℓ := by linarith
    have e3 : ℓ ^ a * ℓ ^ (2 * c) = ℓ ^ (a + 2 * c) := by rw [← Real.rpow_add hℓ0]
    have h5 : 4 * Pa * ℓ ^ (2 * c) ≤ ℓ ^ (a + 2 * c + 1) := by
      calc 4 * Pa * ℓ ^ (2 * c) = 4 * A * (ℓ ^ a * ℓ ^ (2 * c)) := by rw [hPadef]; ring
        _ ≤ ℓ * ℓ ^ (a + 2 * c) := by rw [e3]; gcongr
        _ = ℓ ^ (a + 2 * c + 1) := by rw [mul_comm, Real.rpow_add_one hℓ0.ne']
    have hp0 : 0 ≤ ℓ ^ (a + 2 * c + 1) := Real.rpow_nonneg hℓ0.le _
    have h6 : (1 / 16 : ℝ) ≤ ℓ ^ (a + 2 * c + 1) :=
      le_trans (by norm_num) (Real.one_le_rpow hℓ1 (by positivity))
    have h7 : ℓ ^ (a + 2 * c + 1) + ℓ ^ (a + 2 * c + 1) ≤ ℓ ^ (a + 2 * c + 1 + 1) := by
      rw [Real.rpow_add_one hℓ0.ne' (a + 2 * c + 1)]
      nlinarith
    have h8 : ℓ ^ (a + 2 * c + 1 + 1) ≤ ℓ ^ Cg := hℓpow _ _ (by linarith)
    linarith
  have hNβ0 : 0 ≤ N ^ (-1 + β) := Real.rpow_nonneg hN0.le _
  calc (N * q₀ * (8 * γr ^ 3 * Rad ^ 2 + Lip * Rad) + N * q₀ * X) * era
      ≤ (N * γr * (8 * γr ^ 3 * Rad ^ 2 + Lip * Rad) + N * γr * X') * 2 := by
        have h1 : N * q₀ * X ≤ N * γr * X' := by
          calc N * q₀ * X ≤ N * q₀ * X' := mul_le_mul_of_nonneg_left hX (by positivity)
            _ ≤ N * γr * X' := by gcongr
        have h2 : N * q₀ * (8 * γr ^ 3 * Rad ^ 2 + Lip * Rad) ≤
            N * γr * (8 * γr ^ 3 * Rad ^ 2 + Lip * Rad) := by gcongr
        have h3 : 0 ≤ N * γr * (8 * γr ^ 3 * Rad ^ 2 + Lip * Rad) + N * γr * X' := by positivity
        nlinarith
    _ = N * γr * (8 * γr ^ 3 * Rad ^ 2) * 2 + N * γr * (Lip * Rad) * 2 + N * γr * X' * 2 := by ring
    _ ≤ (1 / 16) * N ^ (-1 + β) + 2 * Pa * ℓ ^ (2 * c) * N ^ (-1 + β) + 2 * Pa * ℓ ^ (2 * c) *
        N ^ (-1 + β) :=
        add_le_add (add_le_add hTa hTb) hTc
    _ = N ^ (-1 + β) * ((1 / 16) + 4 * Pa * ℓ ^ (2 * c)) := by ring
    _ ≤ N ^ (-1 + β) * ℓ ^ Cg := mul_le_mul_of_nonneg_left hcoll hNβ0

/-- Gauge bookkeeping of the phase offset with the condition `a + 3c + 4 ≤ Cg`. -/
private theorem row13_growing_ring_s_lit3_4_aux_phase_book (N ℓ β γr A a c q₀ Rad Lip X era Cg : ℝ)
    (hN1 : 1 ≤ N) (hℓ1 : 1 ≤ ℓ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80) (hA : 0 ≤ A)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hγr0 : 0 ≤ γr) (hγrc : γr ≤ ℓ ^ c) (hq₀ : 0 ≤ q₀) (hq₀γ : q₀ ≤ γr)
    (hRad : Rad = N ^ (-2 + 9 / 4 * β)) (hLip0 : 0 ≤ Lip)
    (hLiple : Lip ≤ γr * (A * ℓ ^ a) * N ^ (-(1 / 2 : ℝ)))
    (hX : X ≤ (A * ℓ ^ a) * (N ^ (β / 2) * γr) * N ^ (-2 + β / 2)) (hera0 : 0 ≤ era)
    (hera : era ≤ 2 * γr)
    (hpoly : ℓ ^ (1 + 4 * c + a) * N ^ (-(1 / 2 : ℝ)) ≤ 1 / (4 * (64 + 8 * A)))
    (hℓbig : 8 * (A + 1) ≤ ℓ)
    (hCg : a + 3 * c + 4 ≤ Cg) :
    (N * q₀ * (8 * γr ^ 3 * Rad ^ 2 + Lip * Rad) + N * q₀ * X) * era ≤ N ^ (-1 + β) * ℓ ^ Cg := by
  have hℓ0 : 0 < ℓ := by linarith
  have h0 := row13_growing_ring_s_lit3_4_aux_phase_book0 N ℓ β γr A a c q₀ Rad Lip X 2 (Cg - c) hN1
      hℓ1 hβ0 hβ1 hA ha hc
    hγr0 hγrc hq₀ hq₀γ hRad hLip0 hLiple hX (by norm_num) le_rfl hpoly hℓbig (by linarith)
  have e : ℓ ^ (Cg - c) * ℓ ^ c = ℓ ^ Cg := by rw [← Real.rpow_add hℓ0]; ring_nf
  have hR0 : 0 ≤ N ^ (-1 + β) * ℓ ^ (Cg - c) := by positivity
  set Y := N * q₀ * (8 * γr ^ 3 * Rad ^ 2 + Lip * Rad) + N * q₀ * X
  by_cases hY0 : 0 ≤ Y
  · calc Y * era ≤ Y * (2 * γr) := mul_le_mul_of_nonneg_left hera hY0
      _ = (Y * 2) * γr := by ring
      _ ≤ (N ^ (-1 + β) * ℓ ^ (Cg - c)) * ℓ ^ c := mul_le_mul h0 hγrc hγr0 hR0
      _ = N ^ (-1 + β) * ℓ ^ Cg := by rw [mul_assoc, e]
  · have h1 : Y * era ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hY0).le hera0
    exact h1.trans (by positivity)

set_option maxHeartbeats 800000 in
-- 251564 heartbeats: 33 `positivity`, 29 `linarith`; 288-line proof, 47-line statement
/-- Ledger of row 13: the offset, phase and velocity errors of the child node, accumulated over the
era, fit under the gauge bounds `N^(-2+2β) P`, `N^(-1+β) P` and the velocity bounds. -/
private theorem row13_growing_ring_s_lit3_4_aux_ledger
    (N ℓ β γr cr Cv Cs LO LI εT εN era q γk q₀ Cg : ℝ)
    (hN0 : 0 < N) (hN1 : 1 ≤ N) (hℓ : ℓ = Real.log N) (hℓ0 : 0 < ℓ) (hℓ1 : 1 ≤ ℓ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 80)
    (hcr0 : 0 ≤ cr) (hγr0 : 0 ≤ γr) (hγr1 : 1 ≤ γr) (hγrle : γr ≤ ℓ ^ cr)
    (hq0 : 0 ≤ q) (hqr : q ≤ γr) (hqγk : q ≤ γk) (hγk1 : 1 ≤ γk) (hq₀0 : 0 ≤ q₀) (hq₀γ : q₀ ≤ γr)
    (hera0 : 0 ≤ era) (hera : era ≤ 2 * γr) (hLO0 : 0 ≤ LO) (hLI0 : 0 ≤ LI) (hLO4 : LO ≤ 4)
    (hLIγ : LI ≤ 13 / 10 * γr)
    (hεT0 : 0 ≤ εT) (hεN0 : 0 ≤ εN) (hSt : εT * era * γk ≤ 1 / 2)
    (hSn : εN * era * (1 + LO + LI) * γk ≤ 1 / 16)
    (hΘ1 : (((2 * (6 * cr + |Cv| + 1) / β) ^ (6 * cr + |Cv| + 1) /
      (1 / (4 * (144 + 216 * |Cv|)))) ^ (2 / β)) ≤ N)
    (hΘ2 : (((2 * (2 * (1 + 3 * cr + |Cv|) + 2 + cr) / (β / 4)) ^
      (2 * (1 + 3 * cr + |Cv|) + 2 + cr) /
      (1 / (648 * Real.exp (4 + 3 / 2) * (|Cv| + 1)))) ^ (2 / (β / 4))) ≤ N)
    (hℓ3' : 324 * Real.exp (4 + 3 / 2) * (|Cv| + 1) ≤ ℓ) (hℓCs : |Cs| ≤ ℓ)
    (hs2 : Real.sqrt 2 ≤ 3 / 2)
    (hCg : 2 * (1 + 3 * cr + |Cv|) + 3 + cr + (|Cs| + 1) ≤ Cg) :
    ((εT +
      2 * (εT + (8 * γr ^ 3 * N ^ (-2 + 9 / 4 * β) +
        max (6 * (N ^ (β / 2) * γr) * (Cv * ℓ ^ Cv) *
          (N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * N ^ (-2 + 9 / 4 * β))) 0)) * q) * era ≤ 2) ∧
    (εN * (3 + LO + LI) * era ≤ 1 / 2) ∧
    ((8 * γr ^ 3 * N ^ (-2 + 9 / 4 * β) +
      max (6 * (N ^ (β / 2) * γr) * (Cv * ℓ ^ Cv) *
        (N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * N ^ (-2 + 9 / 4 * β))) 0) * q *
      (3 + LO + LI) * era ≤ 1 / 2) ∧
    ((3 + LO + LI) * q * Real.exp (4 + 3 / 2) *
      ((Cv * ℓ ^ Cv * 6 * (N ^ (β / 2) * γr) * N ^ (-2 + 3 / 2 * β)) +
        (Real.sqrt 2 * (6 * |Cv| * ℓ ^ |Cv|) * γr * ℓ ^
          ((1 + 3 * cr + |Cv|) + 3) * N ^ (-2 + 2 * β))) * era ≤ N ^ (-2 + 9 / 4 * β) / 2) ∧
    ((3 + LO + LI) * q * Real.exp (4 + 3 / 2) *
      ((Cv * ℓ ^ Cv * 6 * (N ^ (β / 2) * γr) * N ^ (-2 + 3 / 2 * β)) +
        (Real.sqrt 2 * (6 * |Cv| * ℓ ^ |Cv|) * γr * ℓ ^
          ((1 + 3 * cr + |Cv|) + 3) * N ^ (-2 + 2 * β))) * era ≤ N ^ (-2 + 2 * β) * ℓ ^ Cg) ∧
    (Cs * ℓ ^ Cs ≤ ℓ ^ Cg) ∧
    ((N * q₀ * (8 * γr ^ 3 * (N ^ (-2 + 9 / 4 * β)) ^ 2) +
      N * q₀ * (Cv * ℓ ^ Cv * 6 * (N ^ (β / 2) * γr) * N ^ (-2 + β / 2))) * era ≤
      N ^ (-1 + β) * ℓ ^ Cg) ∧
    (max (6 * (N ^ (β / 2) * γr) * N ^ (β / 2) * (Cv * ℓ ^ Cv)) 0 *
      ((N * q₀ * ((8 * γr ^ 3) * (N ^ (-2 + 9 / 4 * β)) ^ 2) +
        N * q₀ * (Cv * ℓ ^ Cv * 6 * (N ^ (β / 2) * γr) * N ^ (-2 + β / 2))) * era) *
      (N * (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤
      (Real.sqrt 2 * (6 * |Cv| * ℓ ^ |Cv|) * γr * ℓ ^
        ((1 + 3 * cr + |Cv|) + 3) * N ^ (-2 + 2 * β))) ∧
    (0 ≤ (Real.sqrt 2 * (6 * |Cv| * ℓ ^ |Cv|) * γr * ℓ ^
      ((1 + 3 * cr + |Cv|) + 3) * N ^ (-2 + 2 * β))) := by
  have hs2' : Real.sqrt 2 ≤ 2 := by linarith [hs2]
  have hW9 : 3 + LO + LI ≤ 9 * γr := by linarith
  set S := N ^ (β / 2) * γr with hSdef
  set ε := Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + 3 / 2 * β) with hεdef
  set Bn := Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + β / 2) with hBndef
  set Q := 6 * |Cv| * ℓ ^ |Cv| with hQdef
  have hCvPa : Cv * ℓ ^ Cv ≤ |Cv| * ℓ ^ |Cv| := by
    calc Cv * ℓ ^ Cv ≤ |Cv| * ℓ ^ Cv := mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg hℓ0.le _)
      _ ≤ |Cv| * ℓ ^ |Cv| :=
        mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_abs_self _)) (abs_nonneg _)
  have hCM : Cv * ℓ ^ Cv * 6 * S ≤ Q * S := by
    by_cases hc : 0 ≤ Cv * ℓ ^ Cv
    · calc Cv * ℓ ^ Cv * 6 * S = 6 * (Cv * ℓ ^ Cv) * S := by ring
        _ ≤ 6 * (|Cv| * ℓ ^ |Cv|) * S := by gcongr
        _ = Q * S := by rw [hQdef]; ring
    · have : Cv * ℓ ^ Cv * 6 * S = (Cv * ℓ ^ Cv) * (6 * S) := by ring
      rw [this]
      exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le (by positivity)).trans (by positivity)
  have hCM' : 6 * S * (Cv * ℓ ^ Cv) ≤ Q * S := by
    rw [show 6 * S * (Cv * ℓ ^ Cv) = Cv * ℓ ^ Cv * 6 * S by ring]; exact hCM
  have hNpow : ∀ x y : ℝ, x ≤ y → N ^ x ≤ N ^ y :=
    fun x y h ↦ Real.rpow_le_rpow_of_exponent_le hN1 h
  have hℓpow : ∀ x y : ℝ, x ≤ y → ℓ ^ x ≤ ℓ ^ y :=
    fun x y h ↦ Real.rpow_le_rpow_of_exponent_le hℓ1 h
  set Rad := N ^ (-2 + 9 / 4 * β) with hRaddef
  have hRadβ : Rad ≤ N ^ (-β) := hNpow _ _ (by linarith)
  set Lip :=
    max (6 * S * (Cv * ℓ ^ Cv) * (N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * Rad)) 0 with hLipdef
  have hLiple : Lip ≤ 2 * (γr * Q) * N ^ (-β) := by
    rw [hLipdef]; refine max_le ?_ (by positivity)
    have e1 : N ^ (β / 2) * N ^ (-(3 / 2 * β)) = N ^ (-β) := by rw [← Real.rpow_add hN0]; ring_nf
    have e2 : N ^ (β / 2) * (N ^ (1 + β / 2) * Rad) = N ^ (-1 + 13 / 4 * β) := by
      rw [hRaddef, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
    have h3 : N ^ (-1 + 13 / 4 * β) ≤ N ^ (-β) := hNpow _ _ (by linarith)
    calc 6 * S * (Cv * ℓ ^ Cv) * (N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * Rad)
        ≤ Q * S * (N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * Rad) :=
          mul_le_mul_of_nonneg_right hCM' (by positivity)
      _ = Q * γr * (N ^ (β / 2) * N ^ (-(3 / 2 * β)) + N ^ (β / 2) * (N ^ (1 + β / 2) * Rad)) := by
        rw [hSdef]; ring
      _ = Q * γr * (N ^ (-β) + N ^ (-1 + 13 / 4 * β)) := by rw [e1, e2]
      _ ≤ Q * γr * (N ^ (-β) + N ^ (-β)) := by gcongr
      _ = 2 * (γr * Q) * N ^ (-β) := by ring
  set ωB := max (6 * S * N ^ (β / 2) * (Cv * ℓ ^ Cv)) 0 with hωBdef
  have hωB0 : 0 ≤ ωB := le_max_right _ _
  have hωBle : ωB ≤ N ^ β * γr * Q := by
    rw [hωBdef]; refine max_le ?_ (by positivity)
    have e3 : N ^ (β / 2) * N ^ (β / 2) = N ^ β := by rw [← Real.rpow_add hN0]; ring_nf
    calc 6 * S * N ^ (β / 2) * (Cv * ℓ ^ Cv) = (Cv * ℓ ^ Cv * 6 * S) * N ^ (β / 2) := by ring
      _ ≤ (Q * S) * N ^ (β / 2) := mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg hN0.le _)
      _ = (N ^ (β / 2) * N ^ (β / 2)) * γr * Q := by rw [hSdef]; ring
      _ = N ^ β * γr * Q := by rw [e3]
  set b₁ := 6 * cr + |Cv| + 1 with hb₁
  have hb₁0 : 0 < b₁ := by rw [hb₁]; positivity
  have hpoly1 := row13_growing_ring_s_lit3_4_aux_polylog β b₁ (1 / (4 * (144 + 216 * |Cv|))) N hβ0
      hb₁0 (by positivity) hN1 hΘ1
  have hpoly1' : ℓ ^ (1 + 4 * cr + |Cv|) * N ^ (-(1 / 2 : ℝ)) ≤
      1 / (4 * (64 + 8 * (6 * |Cv|))) := by
    have h1 : N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-β) := hNpow _ _ (by linarith)
    have h2 : ℓ ^ (1 + 4 * cr + |Cv|) ≤ ℓ ^ b₁ := hℓpow _ _ (by rw [hb₁]; linarith [hcr0])
    calc ℓ ^ (1 + 4 * cr + |Cv|) * N ^ (-(1 / 2 : ℝ)) ≤ ℓ ^ b₁ * N ^ (-β) :=
          mul_le_mul h2 h1 (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hℓ0.le _)
      _ = Real.log N ^ b₁ * N ^ (-β) := by rw [hℓ]
      _ ≤ 1 / (4 * (144 + 216 * |Cv|)) := hpoly1
      _ ≤ 1 / (4 * (64 + 8 * (6 * |Cv|))) := by
          apply one_div_le_one_div_of_le (by positivity); linarith [abs_nonneg Cv]
  have hk3 : (8 * γr ^ 3 * Rad + Lip) * q * (3 + LO + LI) * era ≤ 1 / 2 := by
    have hA : 8 * γr ^ 3 * Rad + Lip ≤ (8 * ℓ ^ (3 * cr) + 2 * (γr * Q)) * N ^ (-β) := by
      have h1 : γr ^ 3 ≤ (ℓ ^ cr) ^ 3 := pow_le_pow_left₀ hγr0 hγrle 3
      have h2 : (ℓ ^ cr) ^ 3 = ℓ ^ (3 * cr) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; ring_nf
      have h3 : 8 * γr ^ 3 * Rad ≤ 8 * ℓ ^ (3 * cr) * N ^ (-β) := by
        calc 8 * γr ^ 3 * Rad ≤ 8 * (ℓ ^ cr) ^ 3 * N ^ (-β) := by gcongr
          _ = 8 * ℓ ^ (3 * cr) * N ^ (-β) := by rw [h2]
      rw [add_mul]; exact add_le_add h3 hLiple
    have hB : (8 * ℓ ^ (3 * cr) + 2 * (γr * Q)) * γr * (9 * γr) * (2 * γr) ≤
        (144 + 216 * |Cv|) * ℓ ^ b₁ := by
      have e1 : ℓ ^ (3 * cr) * ℓ ^ cr * ℓ ^ cr * ℓ ^ cr = ℓ ^ (6 * cr) := by
        rw [← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]; ring_nf
      have e2 : ℓ ^ cr * ℓ ^ |Cv| * ℓ ^ cr * ℓ ^ cr * ℓ ^ cr = ℓ ^ (4 * cr + |Cv|) := by
        rw [← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0,
            ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]; ring_nf
      have f1 : ℓ ^ (6 * cr) ≤ ℓ ^ b₁ := hℓpow _ _ (by rw [hb₁]; linarith [abs_nonneg Cv])
      have f2 : ℓ ^ (4 * cr + |Cv|) ≤ ℓ ^ b₁ := hℓpow _ _ (by rw [hb₁]; linarith [hcr0])
      calc (8 * ℓ ^ (3 * cr) + 2 * (γr * Q)) * γr * (9 * γr) * (2 * γr)
          ≤ (8 * ℓ ^ (3 * cr) + 2 * (ℓ ^ cr * Q)) * ℓ ^ cr * (9 * ℓ ^ cr) *
            (2 * ℓ ^ cr) := by gcongr
        _ = 144 * (ℓ ^ (3 * cr) * ℓ ^ cr * ℓ ^ cr * ℓ ^ cr) +
            216 * |Cv| * (ℓ ^ cr * ℓ ^ |Cv| * ℓ ^ cr * ℓ ^ cr * ℓ ^ cr) := by
            linarith
        _ = 144 * ℓ ^ (6 * cr) + 216 * |Cv| * ℓ ^ (4 * cr + |Cv|) := by rw [e1, e2]
        _ ≤ 144 * ℓ ^ b₁ + 216 * |Cv| * ℓ ^ b₁ := by gcongr
        _ = (144 + 216 * |Cv|) * ℓ ^ b₁ := by ring
    have hNn : 0 ≤ N ^ (-β) := Real.rpow_nonneg hN0.le _
    calc (8 * γr ^ 3 * Rad + Lip) * q * (3 + LO + LI) * era
        ≤ ((8 * ℓ ^ (3 * cr) + 2 * (γr * Q)) * N ^ (-β)) * γr * (9 * γr) * (2 * γr) := by gcongr
      _ = ((8 * ℓ ^ (3 * cr) + 2 * (γr * Q)) * γr * (9 * γr) * (2 * γr)) * N ^ (-β) := by ring
      _ ≤ ((144 + 216 * |Cv|) * ℓ ^ b₁) * N ^ (-β) := mul_le_mul_of_nonneg_right hB hNn
      _ = (144 + 216 * |Cv|) * (Real.log N ^ b₁ * N ^ (-β)) := by rw [hℓ]; ring
      _ ≤ (144 + 216 * |Cv|) * (1 / (4 * (144 + 216 * |Cv|))) :=
        mul_le_mul_of_nonneg_left hpoly1 (by positivity)
      _ = 1 / 4 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  have hk1 : (εT + 2 * (εT + (8 * γr ^ 3 * Rad + Lip)) * q) * era ≤ 2 := by
    have h1 : εT * era ≤ 1 / 2 := by
      have : εT * era * 1 ≤ εT * era * γk :=
        mul_le_mul_of_nonneg_left hγk1 (by positivity)
      linarith [hSt]
    have h2 : εT * q * era ≤ 1 / 2 := by
      have : εT * q * era ≤ εT * γk * era := by gcongr
      linarith [hSt]
    have h0 : 0 ≤ (8 * γr ^ 3 * Rad + Lip) * q * era := by positivity
    have h3 : (8 * γr ^ 3 * Rad + Lip) * q * era * 3 ≤
        (8 * γr ^ 3 * Rad + Lip) * q * (3 + LO + LI) * era := by
      have e : (8 * γr ^ 3 * Rad + Lip) * q * (3 + LO + LI) * era =
          (8 * γr ^ 3 * Rad + Lip) * q * era * 3 + (8 * γr ^ 3 * Rad + Lip) * q * era *
            (LO + LI) := by ring
      rw [e]; linarith [mul_nonneg h0 (show 0 ≤ LO + LI by linarith)]
    have e2 : (εT + 2 * (εT + (8 * γr ^ 3 * Rad + Lip)) * q) * era =
        εT * era + 2 * (εT * q * era) + 2 * ((8 * γr ^ 3 * Rad + Lip) * q * era) := by ring
    rw [e2]; linarith [hk3, h1, h2, h3]
  have hk2 : εN * (3 + LO + LI) * era ≤ 1 / 2 := by
    have h1 : εN * era * (1 + LO + LI) ≤ 1 / 16 := by
      have : εN * era * (1 + LO + LI) * 1 ≤ εN * era * (1 + LO + LI) * γk :=
        mul_le_mul_of_nonneg_left hγk1 (by positivity)
      linarith [hSn]
    have h0 : 0 ≤ εN * era := by positivity
    have hPL : 0 ≤ εN * era * (LO + LI) := mul_nonneg h0 (by linarith)
    have e1 : εN * (3 + LO + LI) * era = 3 * (εN * era) + εN * era * (LO + LI) := by ring
    have e2 : εN * era * (1 + LO + LI) = εN * era + εN * era * (LO + LI) := by ring
    rw [e1]; rw [e2] at h1
    linarith
  set b₂ := 1 + 3 * cr + |Cv| with hb₂
  have hb₂0 : 0 < b₂ := by rw [hb₂]; positivity
  set ε₂ := Real.sqrt 2 * Q * γr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β) with hε₂def
  have hε₂0 : 0 ≤ ε₂ := by rw [hε₂def]; positivity
  have hℓb : 1 ≤ ℓ ^ (b₂ + 3) := Real.one_le_rpow hℓ1 (by positivity)
  have hs2' : Real.sqrt 2 ≤ 2 := by linarith [hs2]
  have hCε : (3 + LO + LI) * q * Real.exp (4 + 3 / 2) * (ε + ε₂) * era ≤
      324 * Real.exp (4 + 3 / 2) * |Cv| * ℓ ^ (2 * b₂ + 2 + cr) * N ^ (-2 + 2 * β) := by
    rw [hεdef]
    have hNx : 0 ≤ N ^ (-2 + 3 / 2 * β) := Real.rpow_nonneg hN0.le _
    have e4 : N ^ (β / 2) * N ^ (-2 + 3 / 2 * β) = N ^ (-2 + 2 * β) := by
      rw [← Real.rpow_add hN0]; ring_nf
    have hεb : Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + 3 / 2 * β) ≤ Q * γr * N ^ (-2 + 2 * β) := by
      calc Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + 3 / 2 * β) ≤
            (Q * S) * N ^ (-2 + 3 / 2 * β) := mul_le_mul_of_nonneg_right hCM hNx
        _ = Q * γr * (N ^ (β / 2) * N ^ (-2 + 3 / 2 * β)) := by rw [hSdef]; ring
        _ = Q * γr * N ^ (-2 + 2 * β) := by rw [e4]
    have hin : Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + 3 / 2 * β) + ε₂ ≤
        3 * (Q * γr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β)) := by
      have h1 : Q * γr * N ^ (-2 + 2 * β) ≤ Q * γr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β) := by
        have : Q * γr * N ^ (-2 + 2 * β) = Q * γr * 1 * N ^ (-2 + 2 * β) := by ring
        rw [this]; gcongr
      have h2 : ε₂ ≤ 2 * (Q * γr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β)) := by
        rw [hε₂def]
        calc Real.sqrt 2 * Q * γr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β) =
              Real.sqrt 2 * (Q * γr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β)) := by ring
          _ ≤ 2 * (Q * γr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β)) :=
            mul_le_mul_of_nonneg_right hs2' (by positivity)
      linarith
    have e3 : ℓ ^ cr * ℓ ^ cr * (ℓ ^ |Cv| * ℓ ^ cr * ℓ ^ (b₂ + 3)) * ℓ ^ cr =
        ℓ ^ (2 * b₂ + 2 + cr) := by
      rw [← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0,
          ← Real.rpow_add hℓ0, hb₂]; ring_nf
    have hstep : (3 + LO + LI) * q * Real.exp (4 + 3 / 2) *
        (Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + 3 / 2 * β) + ε₂) * era
        ≤ (9 * γr) * γr * Real.exp (4 + 3 / 2) *
          (3 * (Q * γr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β))) * (2 * γr) := by
      by_cases hX : 0 ≤ Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + 3 / 2 * β) + ε₂
      · gcongr
      · have hneg : (3 + LO + LI) * q * Real.exp (4 + 3 / 2) *
            (Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + 3 / 2 * β) + ε₂) * era ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hX).le) hera0
        exact hneg.trans (by positivity)
    calc (3 + LO + LI) * q * Real.exp (4 + 3 / 2) *
          (Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + 3 / 2 * β) + ε₂) * era
        ≤ (9 * γr) * γr * Real.exp (4 + 3 / 2) * (3 * (Q * γr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β))) *
          (2 * γr) := hstep
      _ ≤ (9 * ℓ ^ cr) * ℓ ^ cr * Real.exp (4 + 3 / 2) *
          (3 * (Q * ℓ ^ cr * ℓ ^ (b₂ + 3) * N ^ (-2 + 2 * β))) * (2 * ℓ ^ cr) := by gcongr
      _ = 324 * Real.exp (4 + 3 / 2) * |Cv| *
          (ℓ ^ cr * ℓ ^ cr * (ℓ ^ |Cv| * ℓ ^ cr * ℓ ^ (b₂ + 3)) * ℓ ^ cr) * N ^ (-2 + 2 * β) := by
          ring
      _ = 324 * Real.exp (4 + 3 / 2) * |Cv| * ℓ ^ (2 * b₂ + 2 + cr) * N ^ (-2 + 2 * β) := by rw [e3]
  set b₅ := 2 * b₂ + 2 + cr with hb₅
  have hb₅0 : 0 < b₅ := by rw [hb₅]; positivity
  have hpoly2 := row13_growing_ring_s_lit3_4_aux_polylog (β / 4) b₅
      (1 / (648 * Real.exp (4 + 3 / 2) * (|Cv| + 1))) N
    (by positivity) hb₅0 (by positivity) hN1 (by rw [hb₅, hb₂]; exact hΘ2)
  have hsmall : (3 + LO + LI) * q * Real.exp (4 + 3 / 2) * (ε + ε₂) * era ≤ Rad / 2 := by
    refine hCε.trans ?_
    have e5 : N ^ (-2 + 2 * β) = N ^ (-(β / 4)) * N ^ (-2 + 9 / 4 * β) := by
      rw [← Real.rpow_add hN0]; ring_nf
    rw [e5, hRaddef, hℓ]
    have hN9 : 0 ≤ N ^ (-2 + 9 / 4 * β) := Real.rpow_nonneg hN0.le _
    calc 324 * Real.exp (4 + 3 / 2) * |Cv| * Real.log N ^ b₅ * (N ^ (-(β / 4)) *
        N ^ (-2 + 9 / 4 * β))
        = (324 * Real.exp (4 + 3 / 2) * |Cv|) * (Real.log N ^ b₅ * N ^ (-(β / 4))) * N ^
          (-2 + 9 / 4 * β) := by ring
      _ ≤ (324 * Real.exp (4 + 3 / 2) * (|Cv| + 1)) *
          (1 / (648 * Real.exp (4 + 3 / 2) * (|Cv| + 1))) * N ^ (-2 + 9 / 4 * β) := by
          have h81 : 324 * Real.exp (4 + 3 / 2) * |Cv| ≤ 324 * Real.exp (4 + 3 / 2) * (|Cv| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h81 hpoly2
            (mul_nonneg (Real.rpow_nonneg (by rw [← hℓ]; exact hℓ0.le) _)
              (Real.rpow_nonneg hN0.le _)) (by positivity)) hN9
      _ = N ^ (-2 + 9 / 4 * β) / 2 := by field_simp; ring
  have hCgh' : 2 * (1 + 3 * cr + |Cv|) + 3 + cr + (|Cs| + 1) ≤ Cg := hCg
  have hCgh : 2 * (1 + 2 * cr + |Cv|) + 4 ≤ Cg := by linarith [abs_nonneg Cs, hcr0]
  have hγbig : 324 * Real.exp (4 + 3 / 2) * |Cv| * ℓ ^ (2 * b₂ + 2 + cr) ≤ ℓ ^ Cg := by
    have h1 : ℓ ^ (2 * b₂ + 2 + cr) * ℓ = ℓ ^ (2 * b₂ + 2 + cr + 1) := by
      rw [Real.rpow_add_one hℓ0.ne']
    have h2 : ℓ ^ (2 * b₂ + 2 + cr + 1) ≤ ℓ ^ Cg :=
      hℓpow _ _ (by rw [hb₂]; linarith [hCgh', abs_nonneg Cs])
    have h3 : 324 * Real.exp (4 + 3 / 2) * |Cv| ≤ ℓ := by
      have h81 : 324 * Real.exp (4 + 3 / 2) * |Cv| ≤ 324 * Real.exp (4 + 3 / 2) * (|Cv| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    calc 324 * Real.exp (4 + 3 / 2) * |Cv| * ℓ ^ (2 * b₂ + 2 + cr) ≤ ℓ * ℓ ^ (2 * b₂ + 2 + cr) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hℓ0.le _)
      _ = ℓ ^ (2 * b₂ + 2 + cr + 1) := by rw [mul_comm, h1]
      _ ≤ ℓ ^ Cg := h2
  have hfin : (3 + LO + LI) * q * Real.exp (4 + 3 / 2) * (ε + ε₂) * era ≤
      N ^ (-2 + 2 * β) * ℓ ^ Cg := by
    refine hCε.trans ?_
    calc 324 * Real.exp (4 + 3 / 2) * |Cv| * ℓ ^ (2 * b₂ + 2 + cr) * N ^ (-2 + 2 * β) =
          N ^ (-2 + 2 * β) * (324 * Real.exp (4 + 3 / 2) * |Cv| * ℓ ^ (2 * b₂ + 2 + cr)) := by ring
      _ ≤ N ^ (-2 + 2 * β) * ℓ ^ Cg := mul_le_mul_of_nonneg_left hγbig (Real.rpow_nonneg hN0.le _)
  have hCsγ : Cs * ℓ ^ Cs ≤ ℓ ^ Cg := by
    have hCsPa2 : Cs * ℓ ^ Cs ≤ |Cs| * ℓ ^ |Cs| := by
      calc Cs * ℓ ^ Cs ≤ |Cs| * ℓ ^ Cs := mul_le_mul_of_nonneg_right (le_abs_self _)
            (Real.rpow_nonneg hℓ0.le _)
        _ ≤ |Cs| * ℓ ^ |Cs| :=
          mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_abs_self _)) (abs_nonneg _)
    refine hCsPa2.trans ?_
    have h3 : |Cs| ≤ ℓ := hℓCs
    calc |Cs| * ℓ ^ |Cs| ≤ ℓ * ℓ ^ |Cs| := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hℓ0.le _)
      _ = ℓ ^ (|Cs| + 1) := by rw [mul_comm, Real.rpow_add_one hℓ0.ne']
      _ ≤ ℓ ^ Cg := hℓpow _ _ (by linarith [hcr0, abs_nonneg Cv])
  have hXle : Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + β / 2) ≤ (6 * |Cv| * ℓ ^ |Cv|) * (N ^ (β / 2) * γr) *
      N ^ (-2 + β / 2) := by
    rw [← hQdef, ← hSdef]; exact mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg hN0.le _)
  have hℓbig : 8 * (6 * |Cv| + 1) ≤ ℓ := by
    have he : 1 ≤ Real.exp (4 + 3 / 2) := by have := Real.add_one_le_exp (4 + 3/2 : ℝ); linarith
    have h0 : 0 ≤ |Cv| + 1 := by positivity
    have h1 : 1 * (|Cv| + 1) ≤ Real.exp (4 + 3 / 2) * (|Cv| + 1) := mul_le_mul_of_nonneg_right he h0
    linarith
  have key := row13_growing_ring_s_lit3_4_aux_phase_book N ℓ β γr (6 * |Cv|) |Cv| cr q₀ Rad 0
    (Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + β / 2)) era Cg hN1 hℓ1 hβ0 hβ1 (by positivity) (abs_nonneg _)
      hcr0 hγr0 hγrle
    (by positivity) hq₀γ hRaddef le_rfl (by positivity) hXle hera0 hera hpoly1' hℓbig
      (by linarith [hCgh, hcr0, abs_nonneg Cv])
  simp only [zero_mul, add_zero] at key
  have key2 := row13_growing_ring_s_lit3_4_aux_phase_book N ℓ β γr (6 * |Cv|) |Cv| cr q₀ Rad 0
    (Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + β / 2)) era (|Cv| + 3 * cr + 4) hN1 hℓ1 hβ0 hβ1 (by positivity)
      (abs_nonneg _) hcr0
    hγr0 hγrle (by positivity) hq₀γ hRaddef le_rfl (by positivity) hXle hera0 hera
      hpoly1' hℓbig le_rfl
  simp only [zero_mul, add_zero] at key2
  have hε₂ : ωB * ((N * q₀ * ((8 * γr ^ 3) * Rad ^ 2) +
        N * q₀ * (Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + β / 2))) * era) * (N * (2 :
          ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ ε₂ := by
    have h2inv : (N * (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ = Real.sqrt 2 / N := by
      rw [Real.sqrt_eq_rpow, mul_inv, ← Real.rpow_neg (by norm_num)]; norm_num; ring
    rw [h2inv]
    have hωN : ωB * (N ^ (-1 + β) * ℓ ^ (|Cv| + 3 * cr + 4)) * (Real.sqrt 2 / N) ≤ ε₂ := by
      have e6 : N ^ β * N ^ (-1 + β) / N = N ^ (-2 + 2 * β) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one N,
            ← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
      have e7 : ℓ ^ (|Cv| + 3 * cr + 4) = ℓ ^ (b₂ + 3) := by rw [hb₂]; ring_nf
      calc ωB * (N ^ (-1 + β) * ℓ ^ (|Cv| + 3 * cr + 4)) * (Real.sqrt 2 / N)
          ≤ (N ^ β * γr * Q) * (N ^ (-1 + β) * ℓ ^ (|Cv| + 3 * cr + 4)) *
            (Real.sqrt 2 / N) := by gcongr
        _ = Real.sqrt 2 * Q * γr * ℓ ^ (|Cv| + 3 * cr + 4) * (N ^ β * N ^ (-1 + β) / N) := by ring
        _ = ε₂ := by rw [e7, e6, hε₂def]
    calc ωB * ((N * q₀ * ((8 * γr ^ 3) * Rad ^ 2) +
          N * q₀ * (Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + β / 2))) * era) * (Real.sqrt 2 / N)
        ≤ ωB * (N ^ (-1 + β) * ℓ ^ (|Cv| + 3 * cr + 4)) * (Real.sqrt 2 / N) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key2 hωB0) (by positivity)
      _ ≤ ε₂ := hωN
  refine ⟨hk1, hk2, hk3, hsmall, hfin, hCsγ, ?_, ?_, hε₂0⟩
  · simp only [hBndef, hRaddef] at key ⊢; exact key
  · simp only [hBndef, hRaddef, hωBdef, hε₂def, hSdef, hQdef] at hε₂ ⊢; exact hε₂

/-- Assembly of row 13: with the offset, phase and velocity bounds, the child layer satisfies
`LnodeGrow` from its insertion to `s`. -/
private theorem row13_growing_ring_s_lit3_4_aux_assemble {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (K : KOp)
    (χ₀ : R2 → ℝ) (Cgh : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (k : ℕ) (s : ℝ)
    (hts : T.pl.t k ≤ s) (htIn : T.pl.tIn (k + 1) = T.pl.t k) (ht0 : 0 ≤ T.pl.t k)
    (hord : ∀ m, m ≤ k → T.pl.tIn m ≤ T.pl.t k) (hNk : 1 ≤ T.pl.N k) (hN1 : 1 ≤ (T.pl.P (k + 1)).N)
    (hkin : T.NodeKinematics k s)
    (hcw : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) s, T.cwt m u = 1)
    (R : Layer.NodeRecipeKin κc (T.pl.P (k + 1)).M (T.nbg (k + 1) s))
    (hR : T.IsKinOnRing (k + 1) s R)
    (Rad ε Bn : ℝ) (hRad : 0 < Rad)
    (hread : ∀ t' ∈ Icc (T.pl.t k) s, ∀ x,
      T.pl.uL (k + 1) t' x = Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ t'
        (x - T.nodeRel (k + 1) t'))
    (hsite : ∀ u ∈ Icc (T.pl.t k) s, ‖Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u 0‖ ≤ ε)
    (hnorm : ∀ u ∈ Icc (T.pl.t k) s, ∀ δ : R2, ‖δ‖ ≤ Rad →
      |inner ℝ ((‖R.xi (T.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T.pl.P (k + 1)).N u)
      (Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u δ)| ≤ Bn)
    (hvelP : T.LandedR (k + 1) → T.pl.t (k + 1) ≤ s → ∀ u ∈ Icc (T.pl.tIn (k + 1)) s,
      ‖T.vNode (k + 1) u‖ ≤ T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^
        (-2 + 3 / 2 * T.betaL (k + 1)) * T.gaugeL Cgh (k + 1))
    (hvnP : T.LandedR (k + 1) → T.pl.t (k + 1) ≤ s → ∀ u ∈ Icc (T.pl.tIn (k + 1)) s,
      |inner ℝ (T.xiHat (k + 1) u) (T.vNode (k + 1) u)| ≤ T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^
          (-2 + T.betaL (k + 1) / 2) * T.gaugeL Cgh (k + 1))
    (hvnP' : T.LandedR (k + 1) → T.pl.t (k + 1) ≤ s → ∀ u ∈ Icc (T.pl.tIn (k + 1)) s,
      |inner ℝ (T.xiHat (k + 1) u) (T.vNode (k + 1) u)| ≤ T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^
          (-2 + T.betaL (k + 1)) * T.gaugeL Cgh (k + 1))
    (Lip ωB ε₂ : ℝ) (hLip : 0 ≤ Lip) (hωB : 0 ≤ ωB) (ωk1 : ℝ → ℝ)
    (hω : ∀ u ∈ Icc (T.pl.t k) s, |ωk1 u| ≤ ωB)
    (hrem : ∀ u ∈ Icc (T.pl.t k) s, ∀ δ : R2, ‖δ‖ ≤ Rad →
      ‖Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u δ -
          Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u 0 -
        (ωk1 u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi (k + 1) u)))
          (Layer.perp (Tower.unitVec (T.pl.xi (k + 1) u))) δ‖ ≤
        Lip * ‖δ‖)
    (G₂ : ℝ) (hG₂ : 0 ≤ G₂)
    (hV : ∀ u ∈ Icc (T.pl.t k) s, ∀ x ∈ Metric.closedBall (0 : R2) (2 * Rad),
      DifferentiableAt ℝ (T.Vlt (k + 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt (k + 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt (k + 1) u)) x‖ ≤ G₂)
    (hvSt : ∀ u ∈ Icc (T.pl.t k) s, T.vSt u (T.xc u) = 0)
    (εT εN LO LI : ℝ) (hεT : 0 ≤ εT) (hεN : 0 ≤ εN) (hLO : 0 ≤ LO) (hLI : 0 ≤ LI)
          (Dk Ek : ℝ → (R2 →L[ℝ] R2)) (trk Λk : ℝ → ℝ)
    (hT1 : ∀ u ∈ Icc (T.pl.t k) s,
          HasDerivWithinAt (T.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T.pl.xi k u))
          (Icc (T.pl.t k) s) u)
    (hDk : ∀ u ∈ Icc (T.pl.t k) s, Dk u = (deriv T.pl.ψ u) • Tower.Jop +
          (trk u) • ContinuousLinearMap.id ℝ R2 +
      (∑ j ∈ Finset.range k, (T.conjFactor j u * T.pl.Omega j u) •
        ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi j u)))
          (Layer.perp (Tower.unitVec (T.pl.xi j u)))) + Ek u)
    (hEk : ∀ u ∈ Icc (T.pl.t k) s, ‖Ek u‖ * (s - T.pl.t k) ≤ 1 / 2)
    (hT2t : ∀ u ∈ Icc (T.pl.t k) s, ‖fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
      (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T.pl.xi k u)))
            (Layer.perp (Tower.unitVec (T.pl.xi k u)))‖ ≤ εT)
    (hT2n : ∀ u ∈ Icc (T.pl.t k) s,
          |inner ℝ (Tower.unitVec (T.pl.xi k u)) ((fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
      (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T.pl.xi k u))) (Layer.perp (Tower.unitVec (T.pl.xi k u))))
      (Layer.perp (Tower.unitVec (T.pl.xi k u))))| ≤ εN)
    (hbudO : ∀ u ∈ Icc (T.pl.t k) s,
          (∑ j ∈ Finset.range k, |T.conjFactor j u * T.pl.Omega j u|) * (s - T.pl.t k) ≤ LO)
    (hΛ0 : Λk (T.pl.t k) = 0) (hΛm : MonotoneOn Λk (Icc (T.pl.t k) s))
    (hΛd : ∀ u ∈ Icc (T.pl.t k) s,
          HasDerivWithinAt Λk (|T.conjFactor k u * T.pl.Omega k u|) (Icc (T.pl.t k) s) u)
          (hΛL : Λk s ≤ LI)
    (hT3 : ∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k, |T.conjFactor j u * T.pl.Omega j u| *
      |inner ℝ (Tower.unitVec (T.pl.xi j u)) (Layer.perp (Tower.unitVec (T.pl.xi k u)))|) * (s -
          T.pl.t k) ≤ 1 / 4)
    (hSW : ∀ u ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN k u‖ ∧
          ‖T.pl.xiN k u‖ ≤ 6.5 / (T.pl.P k).psi0)
    (hT1g : ∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt (T.pl.xi (k + 1))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ (T.Vlt (k + 1) u) (T.nodeRel (k + 1) u)))
          (T.pl.xi (k + 1) u)) (Icc (T.pl.t k) s) u)
    (hstr1 : ∀ u ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN (k + 1) u‖ ∧
          ‖T.pl.xiN (k + 1) u‖ ≤ 6.5 / (T.pl.P (k + 1)).psi0)
    (hphase : ((T.pl.P (k + 1)).N * (6.5 / (T.pl.P (k + 1)).psi0) * (G₂ * Rad ^ 2) +
        (T.pl.P (k + 1)).N * (6.5 / (T.pl.P (k + 1)).psi0) * Bn) * (s - T.pl.t k) ≤
      T.pl.N (k + 1) ^ (-1 + T.betaL (k + 1)) * T.gaugeL Cgh (k + 1))
    (hε₂ : ωB * (((T.pl.P (k + 1)).N * (6.5 / (T.pl.P (k + 1)).psi0) * (G₂ * Rad ^ 2) +
        (T.pl.P (k + 1)).N * (6.5 / (T.pl.P (k + 1)).psi0) * Bn) * (s -
          T.pl.t k)) * ((T.pl.P (k + 1)).N * (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ ε₂)
    (hε₂0 : 0 ≤ ε₂)
    (hk1 : (εT + 2 * (εT + (G₂ * Rad + Lip)) * (6.5 * Real.sqrt 2 / (T.pl.P k).psi0)) *
          (s - T.pl.t k) ≤ 2)
    (hk2 : εN * (3 + LO + LI) * (s - T.pl.t k) ≤ 1 / 2)
    (hk3 : (G₂ * Rad + Lip) * (6.5 * Real.sqrt 2 / (T.pl.P k).psi0) * (3 + LO + LI) *
          (s - T.pl.t k) ≤ 1 / 2)
    (hsmall : (3 + LO + LI) * (6.5 * Real.sqrt 2 / (T.pl.P k).psi0) * Real.exp (4 + 3 / 2) *
      (ε + ε₂) * (s - T.pl.t k) ≤ Rad / 2)
    (hfin : (3 + LO + LI) * (6.5 * Real.sqrt 2 / (T.pl.P k).psi0) * Real.exp (4 + 3 / 2) *
      (ε + ε₂) * (s - T.pl.t k) ≤
      T.pl.N (k + 1) ^ (-2 + 2 * T.betaL (k + 1)) * T.gaugeL Cgh (k + 1))
    :
    T.LnodeGrow Cgh (k + 1) (T.pl.tIn (k + 1)) s := by
  obtain ⟨hsw1, hsw2⟩ := hSW (T.pl.t k) ⟨le_rfl, hts⟩
  have hψposk : 0 < (T.pl.P k).psi0 := by
    have h : (0 : ℝ) < 6.5 / (T.pl.P k).psi0 := lt_of_lt_of_le (by positivity) (hsw1.trans hsw2)
    by_contra hc; push Not at hc
    have : 6.5 / (T.pl.P k).psi0 ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hc
    linarith
  obtain ⟨hst1, hst2⟩ := hstr1 (T.pl.t k) ⟨le_rfl, hts⟩
  have hψpos : 0 < (T.pl.P (k + 1)).psi0 := by
    have h : (0 : ℝ) < 6.5 / (T.pl.P (k + 1)).psi0 :=
      lt_of_lt_of_le (by positivity) (hst1.trans hst2)
    by_contra hc; push Not at hc
    have : 6.5 / (T.pl.P (k + 1)).psi0 ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hc
    linarith
  set m : ℝ := T.pl.N k * (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hm
  set M : ℝ := T.pl.N k * (6.5 / (T.pl.P k).psi0) with hM
  have hm0 : 0 < m := by rw [hm]; positivity
  have hmM : m ≤ M := by
    rw [hm, hM]; exact mul_le_mul_of_nonneg_left (hsw1.trans hsw2) (by linarith)
  have hMm : M / m = 6.5 * Real.sqrt 2 / (T.pl.P k).psi0 := by
    rw [hM, hm]
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
    rw [h2]; field_simp
  have hxi : ∀ u, T.pl.xi k u = T.pl.N k • T.pl.xiN k u := fun u ↦ rfl
  have hξm : ∀ u ∈ Icc (T.pl.t k) s, m ≤ ‖T.pl.xi k u‖ ∧ ‖T.pl.xi k u‖ ≤ M := by
    intro u hu
    obtain ⟨h1, h2⟩ := hSW u hu
    rw [hxi, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hm, hM]
    exact ⟨mul_le_mul_of_nonneg_left h1 (by linarith), mul_le_mul_of_nonneg_left h2 (by linarith)⟩
  have hχ01 : ∀ u, 0 ≤ T.cwt (k + 1) u ∧ T.cwt (k + 1) u ≤ 1 :=
    fun u ↦ TowerData.cwt_mem_Icc T (k + 1) u
  have hd : ∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt (T.nodeRel (k + 1))
      (T.Vlt (k + 1) u (T.nodeRel (k + 1) u) - T.Vlt (k + 1) u 0 -
        T.cwt (k + 1) u • Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u
          (-T.nodeRel (k + 1) u))
        (Icc (T.pl.t k) s) u := by
    intro u hu
    refine (row13_growing_ring_s_lit3_4_aux_dODE T k s hkin htIn ht0 hord hcw u hu).congr_deriv ?_
    have h1 : T.vStS u 0 = 0 := by unfold Tower.TowerData.vStS; rw [add_zero]; exact hvSt u hu
    have h2 : T.pl.uL (k + 1) u 0 =
        Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u (-T.nodeRel (k + 1) u) := by
      cas
    rw [h1, h2, add_zero]
  have hd0 : T.nodeRel (k + 1) (T.pl.t k) = 0 := by
    unfold Tower.TowerData.nodeRel
    rw [← htIn, hkin.insert (k + 1) (by omega) le_rfl (by rw [htIn]; exact hts), sub_self]
  set sk0 : ℝ → R2 := fun u ↦
      (ωk1 u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi (k + 1) u)))
      (Layer.perp (Tower.unitVec (T.pl.xi (k + 1) u))) (-T.nodeRel (k + 1) u) with hsk0def
  set rr0 : ℝ → R2 := fun u ↦
      Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u (-T.nodeRel (k + 1) u) -
      Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u 0 - sk0 u with hrr0def
  set f0 : ℝ → R2 := fun u ↦
      T.cwt (k + 1) u • Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u 0 with hf0def
  set sk : ℝ → R2 := fun u ↦ T.cwt (k + 1) u • sk0 u with hskdef
  set rr : ℝ → R2 := fun u ↦ T.cwt (k + 1) u • rr0 u with hrrdef
  have hw : ∀ u ∈ Icc (T.pl.t k) s,
      T.cwt (k + 1) u • Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k)
      χ₀ u (-T.nodeRel (k + 1) u) = f0 u + sk u + rr u := by
    intro u _; simp only [hrrdef, hskdef, hf0def, hrr0def, ← smul_add]; congr 1; abel
  have hrr : ∀ u ∈ Icc (T.pl.t k) s, ‖T.nodeRel (k + 1) u‖ ≤ Rad →
      ‖rr u‖ ≤ Lip * ‖T.nodeRel (k + 1) u‖ := by
    intro u hu hdu
    have h := hrem u hu (-T.nodeRel (k + 1) u) (by rw [norm_neg]; exact hdu)
    rw [norm_neg] at h
    have h0 : ‖rr0 u‖ ≤ Lip * ‖T.nodeRel (k + 1) u‖ := by simpa only [hrr0def, hsk0def] using h
    calc ‖rr u‖ = |T.cwt (k + 1) u| * ‖rr0 u‖ := by simp only [hrrdef, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (Lip * ‖T.nodeRel (k + 1) u‖) := by
          rw [abs_of_nonneg (hχ01 u).1]; exact mul_le_mul (hχ01 u).2 h0 (norm_nonneg _) zero_le_one
      _ = Lip * ‖T.nodeRel (k + 1) u‖ := one_mul _
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hsite (T.pl.t k) ⟨le_rfl, hts⟩)
  have hsite' : ∀ u ∈ Icc (T.pl.t k) s, ‖f0 u‖ ≤ ε := by
    intro u hu
    calc ‖f0 u‖ = |T.cwt (k + 1) u| * ‖Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u
          0‖ := by simp only [hf0def, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ε := by
        rw [abs_of_nonneg (hχ01 u).1]; exact mul_le_mul (hχ01 u).2 (hsite u hu)
            (norm_nonneg _) zero_le_one
      _ = ε := one_mul _
  have hξd : ∀ u ∈ Icc (T.pl.t k) s, ∀ v : R2,
      inner ℝ (-(ContinuousLinearMap.adjoint (Dk u)) (T.pl.xi k u)) v =
        -inner ℝ (T.pl.xi k u) (Dk u v) := by
    intro u _ v
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  have hunit : ∀ u, Tower.unitVec (T.pl.xi k u) = (‖T.pl.xi k u‖)⁻¹ • T.pl.xi k u :=
    fun u ↦ row13_growing_ring_s_lit3_4_aux_unit_eq _
  have hT2t' : ∀ u ∈ Icc (T.pl.t k) s, ‖fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
      (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
        (innerSL ℝ ((‖T.pl.xi k u‖)⁻¹ • T.pl.xi k u))
        (Layer.perp ((‖T.pl.xi k u‖)⁻¹ • T.pl.xi k u))‖ ≤ εT := by
    intro u hu; rw [← hunit]; exact hT2t u hu
  have hT2n' : ∀ u ∈ Icc (T.pl.t k) s,
      |inner ℝ ((‖T.pl.xi k u‖)⁻¹ • T.pl.xi k u) ((fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
      (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
        (innerSL ℝ ((‖T.pl.xi k u‖)⁻¹ • T.pl.xi k u))
        (Layer.perp ((‖T.pl.xi k u‖)⁻¹ • T.pl.xi k u))) (Layer.perp
          ((‖T.pl.xi k u‖)⁻¹ • T.pl.xi k u)))| ≤
          εN := by
    intro u hu; rw [← hunit]; exact hT2n u hu
  have hΛnn : ∀ u ∈ Icc (T.pl.t k) s, 0 ≤ Λk u := fun u hu ↦ by
    rw [← hΛ0]; exact hΛm ⟨le_rfl, hts⟩ hu hu.1
  have hΛc : ContinuousOn Λk (Icc (T.pl.t k) s) := fun u hu ↦ (hΛd u hu).continuousWithinAt
  have hT3' : ∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k, |T.conjFactor j u * T.pl.Omega j u| *
      |inner ℝ (Tower.unitVec (T.pl.xi j u)) (Layer.perp ((‖T.pl.xi k u‖)⁻¹ • T.pl.xi k u))|) * (s -
          T.pl.t k) ≤ 1 / 4 := by
    intro u hu; rw [← hunit]; exact hT3 u hu
  have hxg : ∀ u ∈ Icc (T.pl.t k) s, R.xi (T.pl.P (k + 1)).N u = T.pl.xi (k + 1) u := by
    intro u hu
    have hu' : u ∈ Icc (T.pl.tIn (k + 1)) s := by rw [htIn]; exact hu
    change (T.pl.P (k + 1)).N • R.xiN u = T.pl.N (k + 1) • T.pl.xiN (k + 1) u
    rw [hR.xiN_eq u hu']
    congr 1
  have hpN' : T.pl.N (k + 1) = (T.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  set M₁ := (T.pl.P (k + 1)).N * (6.5 / (T.pl.P (k + 1)).psi0) with hM₁def
  set m₁ := (T.pl.P (k + 1)).N * (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hm₁def
  have hm₁0 : 0 < m₁ := by rw [hm₁def]; positivity
  have hM₁ : ∀ u ∈ Icc (T.pl.t k) s, ‖T.pl.xi (k + 1) u‖ ≤ M₁ := by
    intro u hu
    change ‖T.pl.N (k + 1) • T.pl.xiN (k + 1) u‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, hpN', abs_of_nonneg (by linarith), hM₁def]
    exact mul_le_mul_of_nonneg_left (hstr1 u hu).2 (by linarith)
  have hm₁ : ∀ u ∈ Icc (T.pl.t k) s, m₁ ≤ ‖T.pl.xi (k + 1) u‖ := by
    intro u hu
    change _ ≤ ‖T.pl.N (k + 1) • T.pl.xiN (k + 1) u‖
    rw [norm_smul, Real.norm_eq_abs, hpN', abs_of_nonneg (by linarith), hm₁def]
    exact mul_le_mul_of_nonneg_left (hstr1 u hu).1 (by linarith)
  set εn := M₁ * Bn with hεndef
  have hεnδ : ∀ u ∈ Icc (T.pl.t k) s, ∀ δ : R2, ‖δ‖ ≤ Rad →
      |inner ℝ (T.pl.xi (k + 1) u) (Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u δ)| ≤
      εn := by
    intro u hu δ hδ
    have h := hnorm u hu δ hδ
    rw [hxg u hu] at h
    have hB0 : 0 ≤ Bn := (abs_nonneg _).trans h
    rw [hεndef]
    rcases eq_or_ne (T.pl.xi (k + 1) u) 0 with hz | hz
    · rw [hz, inner_zero_left, abs_zero]; exact mul_nonneg (by positivity) hB0
    · have hn : ‖T.pl.xi (k + 1) u‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have : inner ℝ (T.pl.xi (k + 1) u) (Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u δ) =
          ‖T.pl.xi (k + 1) u‖ * inner ℝ ((‖T.pl.xi (k + 1) u‖)⁻¹ • T.pl.xi (k + 1) u)
            (Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u δ) := by
        rw [real_inner_smul_left]; field_simp
      rw [this, abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (hM₁ u hu) h (abs_nonneg _) (by positivity)
  have hεn : ∀ u ∈ Icc (T.pl.t k) s,
      |inner ℝ (T.pl.xi (k + 1) u) (Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u 0)| ≤ εn :=
    fun u hu ↦ hεnδ u hu 0 (by rw [norm_zero]; exact hRad.le)
  have hεn0 : 0 ≤ εn := (abs_nonneg _).trans (hεn (T.pl.t k) ⟨le_rfl, hts⟩)
  have hξd1 : ∀ u ∈ Icc (T.pl.t k) s, ∀ v : R2,
      inner ℝ (-(ContinuousLinearMap.adjoint (fderiv ℝ (T.Vlt (k + 1) u) (T.nodeRel (k + 1) u)))
        (T.pl.xi (k + 1) u)) v =
        -inner ℝ (T.pl.xi (k + 1) u) (fderiv ℝ (T.Vlt (k + 1) u) (T.nodeRel (k + 1) u) v) := by
    intro u _ v; rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  have hwφ : ∀ t ∈ Icc (T.pl.t k) s, (∀ u ∈ Icc (T.pl.t k) t, ‖T.nodeRel (k + 1) u‖ ≤ Rad) →
      ∀ u ∈ Icc (T.pl.t k) t, |inner ℝ (T.pl.xi (k + 1) u)
        (T.cwt (k + 1) u • Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u
          (-T.nodeRel (k + 1) u))| ≤ εn := by
    intro t ht hbar u hu
    have h := hεnδ u ⟨hu.1, hu.2.trans ht.2⟩ (-T.nodeRel (k + 1) u)
        (by rw [norm_neg]; exact hbar u hu)
    rw [inner_smul_right, abs_mul, abs_of_nonneg (hχ01 u).1]
    calc T.cwt (k + 1) u * |inner ℝ (T.pl.xi (k + 1) u)
          (Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u (-T.nodeRel (k + 1) u))| ≤ 1 * εn :=
          mul_le_mul (hχ01 u).2 h (abs_nonneg _) zero_le_one
      _ = εn := one_mul _
  have hphase_on : ∀ t ∈ Icc (T.pl.t k) s, (∀ u ∈ Icc (T.pl.t k) t, ‖T.nodeRel (k + 1) u‖ ≤ Rad) →
      ∀ u ∈ Icc (T.pl.t k) t, |inner ℝ (T.pl.xi (k + 1) u) (T.nodeRel (k + 1) u)| ≤
        (M₁ * (G₂ * Rad ^ 2) + εn) * (u - T.pl.t k) := by
    intro t ht hbar
    have hsub : Icc (T.pl.t k) t ⊆ Icc (T.pl.t k) s := Icc_subset_Icc le_rfl ht.2
    exact row13_growing_ring_s_lit3_4_aux_phase (d := T.nodeRel (k + 1))
        (Vf := fun u ↦ T.Vlt (k + 1) u)
      (w := fun u ↦ T.cwt (k + 1) u • Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u
        (-T.nodeRel (k + 1) u)) (ξ := T.pl.xi (k + 1))
      Rad G₂ M₁ εn hRad.le hG₂ (by positivity)
      (fun u hu ↦ (hd u (hsub hu)).mono hsub) hd0 hbar (fun u hu ↦ hV u (hsub hu))
      (fun u hu ↦ (hT1g u (hsub hu)).mono hsub) (fun u hu ↦ hξd1 u (hsub hu))
        (fun u hu ↦ hM₁ u (hsub hu)) (hwφ t ht hbar)
  have hsk : ∀ t ∈ Icc (T.pl.t k) s, (∀ u ∈ Icc (T.pl.t k) t, ‖T.nodeRel (k + 1) u‖ ≤ Rad) →
      ∀ u ∈ Icc (T.pl.t k) t, ‖sk u‖ ≤ ε₂ := by
    intro t ht hbar u hu
    have hu' : u ∈ Icc (T.pl.t k) s := ⟨hu.1, hu.2.trans ht.2⟩
    have hφ := hphase_on t ht hbar u hu
    have hξn : 0 < ‖T.pl.xi (k + 1) u‖ := lt_of_lt_of_le hm₁0 (hm₁ u hu')
    have hsksk0 : ‖sk u‖ ≤ ‖sk0 u‖ := by
      have : ‖sk u‖ = |T.cwt (k + 1) u| * ‖sk0 u‖ := by
        simp only [hskdef, norm_smul, Real.norm_eq_abs]
      rw [this, abs_of_nonneg (hχ01 u).1]
      exact (mul_le_mul_of_nonneg_right (hχ01 u).2 (norm_nonneg _)).trans (by rw [one_mul])
    have hnorm2 : ‖sk0 u‖ ≤ |ωk1 u| *
        (|inner ℝ (T.pl.xi (k + 1) u) (T.nodeRel (k + 1) u)| / ‖T.pl.xi (k + 1) u‖) := by
      simp only [hsk0def, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
          Real.norm_eq_abs,
        row13_growing_ring_s_lit3_4_aux_unit_eq, Tower.frame2D_facts_aux_perp_smul,
          real_inner_smul_left, inner_neg_right]
      try rw [Tower.frame2D_facts_aux_norm_perp]
      rw [abs_neg, abs_mul, abs_inv, abs_norm]
      have : ‖T.pl.xi (k + 1) u‖⁻¹ * ‖T.pl.xi (k + 1) u‖ = 1 := inv_mul_cancel₀ hξn.ne'
      rw [this, mul_one, div_eq_inv_mul]
    have hq : |inner ℝ (T.pl.xi (k + 1) u) (T.nodeRel (k + 1) u)| / ‖T.pl.xi (k + 1) u‖ ≤
        ((M₁ * (G₂ * Rad ^ 2) + εn) * (s - T.pl.t k)) * m₁⁻¹ := by
      rw [div_eq_mul_inv]
      have h1 : |inner ℝ (T.pl.xi (k + 1) u) (T.nodeRel (k + 1) u)| ≤
          (M₁ * (G₂ * Rad ^ 2) + εn) * (s - T.pl.t k) :=
        hφ.trans (mul_le_mul_of_nonneg_left (by linarith [hu.2, ht.2]) (by positivity))
      exact mul_le_mul h1 (by rw [inv_le_inv₀ hξn hm₁0]; exact hm₁ u hu') (by positivity)
          (by positivity)
    calc ‖sk u‖ ≤
          |ωk1 u| * (|inner ℝ (T.pl.xi (k + 1) u)
            (T.nodeRel (k + 1) u)| / ‖T.pl.xi (k + 1) u‖) := hsksk0.trans hnorm2
      _ ≤ ωB * (((M₁ * (G₂ * Rad ^ 2) + εn) * (s - T.pl.t k)) * m₁⁻¹) :=
          mul_le_mul (hω u hu') hq (by positivity) hωB
      _ ≤ ε₂ := by linarith
  have hk1' : (εT + 2 * (εT + (G₂ * Rad + Lip)) * (M / m)) * (s - T.pl.t k) ≤ 2 := by
    rw [hMm]; exact hk1
  have hk3' : (G₂ * Rad + Lip) * (M / m) * (3 + LO + LI) * (s - T.pl.t k) ≤ 1 / 2 := by
    rw [hMm]; exact hk3
  have hsmall' : (3 + LO + LI) * (M / m) * Real.exp (4 + 3 / 2) * (ε + ε₂) * (s - T.pl.t k) ≤
      Rad / 2 := by rw [hMm]; exact hsmall
  have hcore := row13_growing_ring_s_lit3_4_aux_coreV (d := T.nodeRel (k + 1))
      (Vf := fun u ↦ T.Vlt (k + 1) u)
    (w := fun u ↦ T.cwt (k + 1) u • Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u
      (-T.nodeRel (k + 1) u)) (f0 := f0) (sk := sk) (r := rr)
    (ξ := T.pl.xi k) (ξd := fun u ↦ -(ContinuousLinearMap.adjoint (Dk u)) (T.pl.xi k u))
      (Dk := Dk) (Ek := Ek)
    (ψ := fun u ↦ deriv T.pl.ψ u) (trk := trk) (Om := fun u ↦ T.conjFactor k u * T.pl.Omega k u)
      (Λ := Λk) (k := k)
    (om := fun j u ↦ T.conjFactor j u * T.pl.Omega j u)
      (eh := fun j u ↦ Tower.unitVec (T.pl.xi j u))
    Rad G₂ Lip ε ε₂ εT εN LO LI m M hts hRad hG₂ hLip hε0 hε₂0 hεT hεN hLO hLI hm0 hmM hd hd0 hw hV
      hrr hsite' hsk hT1 hξd hξm hDk
    (fun u _ j _ ↦ row13_growing_ring_s_lit3_4_aux_unit_le _) hEk hT2t' hT2n' hbudO
    (fun u hu ↦ hΛd u ⟨hu.1, hu.2.le⟩) hΛ0 hΛc hΛnn hΛm hΛL hT3' hk1' hk2 hk3' hsmall'
  have hdist : ∀ u ∈ Icc (T.pl.tIn (k + 1)) s, ‖T.nodeRel (k + 1) u‖ ≤
      T.pl.N (k + 1) ^ (-2 + 2 * T.betaL (k + 1)) * T.gaugeL Cgh (k + 1) := by
    intro u hu
    rw [htIn] at hu
    refine (hcore u hu).trans (le_trans ?_ hfin)
    rw [hMm]
    have hC0 : 0 ≤ (3 + LO + LI) * (6.5 * Real.sqrt 2 / (T.pl.P k).psi0) * Real.exp (4 + 3 / 2) *
        (ε + ε₂) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hC0
  have hbar : ∀ u ∈ Icc (T.pl.t k) s, ‖T.nodeRel (k + 1) u‖ ≤ Rad := by
    intro u hu
    refine (hcore u hu).trans ?_
    have hC0 : 0 ≤ (3 + LO + LI) * (M / m) * Real.exp (4 + 3 / 2) * (ε + ε₂) := by positivity
    have := mul_le_mul_of_nonneg_left (show u - T.pl.t k ≤ s - T.pl.t k by linarith [hu.2]) hC0
    linarith [hsmall']
  have hph := hphase_on s ⟨hts, le_rfl⟩ hbar
  refine ⟨hvelP, hvnP', hvnP, hdist, fun _ u hu ↦ ?_⟩
  rw [htIn] at hu
  refine (hph u hu).trans (le_trans ?_ hphase)
  rw [hM₁def, hεndef]
  have h0 : 0 ≤ M₁ * (G₂ * Rad ^ 2) + εn := by positivity
  rw [hM₁def, hεndef] at h0
  have h1 : u - T.pl.t k ≤ s - T.pl.t k := by linarith [hu.2]
  exact mul_le_mul_of_nonneg_left h1 h0

/-- Row 13 for the growing child layer: above a frequency threshold, under the row hypotheses and
with the older layers at full centre weight, the child layer `k + 1` satisfies the node bounds
`LnodeGrow` from its insertion to `s`. -/
theorem row13_growing_ring (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ Cr : ℝ → ℝ, ∃ E₁ : ℝ → ℝ, ∀ Cgh : ℝ → ℝ, (∀ β, 0 < β → β ≤ 1 / 80 → E₁ β ≤ Cgh β) →
    ∃ thr : ℝ → ℝ, ∀ (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k : ℕ) (s : ℝ), T.pl.t k ≤ s →
    (0 < (T.pl.P (k + 1)).β ∧ (T.pl.P (k + 1)).β ≤ 1 / 80) → thr (T.pl.P (k + 1)).β ≤
      T.pl.N (k + 1) →
    (∀ β, Cr β ≤ Cg β) → T.gaugeL Cg (k + 1) ≤ T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 4) →
    T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) →
    T.pl.tIn (k + 1) = T.pl.t k → 0 ≤ T.pl.t k → s - T.pl.t k ≤ 2 * T.gaugeL Cr (k + 1) →
    (∀ m, m ≤ k → T.pl.tIn m ≤ T.pl.t k) →
    (∀ (R : Layer.NodeRecipeKin κc (T.pl.P (k + 1)).M (T.nbg (k + 1) s)),
      T.IsKinOnRing (k + 1) s R →
      (∃ Kc : Layer.S4Const, Layer.RecipeHyp (T.pl.P (k + 1)) R Kc (T.pl.N k)
        (Cr (T.pl.P (k + 1)).β)) →
      (T.LandedR (k + 1) → T.pl.t (k + 1) ≤ s → T.StageSizesAtRing K hK χ₀ hχ Cr (k + 1) s) →
      (∀ R' : Layer.NodeRecipeKin κc (T.pl.P (k + 1)).M (T.nbg (k + 1) s),
        T.IsKinOnRing (k + 1) s R' →
        (∀ u ∈ Icc (T.pl.t k) s, ∀ x : R2, T.pl.uL (k + 1) u x =
          Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u (x - T.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) s, ‖Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β
            (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) * T.pl.N (k + 1) ^
              (-2 + 3 / 2 * (T.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) s, ∀ δ : R2, ‖δ‖ ≤
          T.pl.N (k + 1) ^ (-2 + 9 / 4 * (T.pl.P (k + 1)).β) →
          |inner ℝ ((‖R'.xi (T.pl.P (k + 1)).N u‖)⁻¹ • R'.xi (T.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β
              (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) * T.pl.N (k + 1) ^
              (-2 + (T.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) s, |ωk1 u| ≤
              6 * (T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) *
              T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) *
            (NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β
              (Cr (T.pl.P (k + 1)).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ∀ δ : R2, ‖δ‖ ≤
              T.pl.N (k + 1) ^ (-2 + 9 / 4 * (T.pl.P (k + 1)).β) →
            ‖Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u δ -
              Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight
                  (innerSL ℝ (Tower.unitVec (T.pl.xi (k + 1) u)))
                  (Layer.perp (Tower.unitVec (T.pl.xi (k + 1) u))) δ‖ ≤
              6 * (T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) *
                (NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
                  Real.log (T.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β
                  (Cr (T.pl.P (k + 1)).β) χ₀ hχ) *
                (T.pl.N (k + 1) ^ (-(3 / 2 * (T.pl.P (k + 1)).β)) * ‖δ‖ +
                  T.pl.N (k + 1) ^ (1 + (T.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2))) ∧
        Layer.sigmaNext κc Pr (T.pl.P (k + 1)) R' (T.pl.N k) s ≤
              T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) →
      (∀ u ∈ Icc (T.pl.t k) s, ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N (k + 1) ^
              (-2 + 9 / 4 * (T.pl.P (k + 1)).β)),
        DifferentiableAt ℝ (T.Vlt (k + 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt (k + 1) u)) x ∧
        ‖fderiv ℝ (T.Vlt (k + 1) u) x‖ ≤ 4 * T.gaugeL Cr (k + 1) ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ (T.Vlt (k + 1) u)) x‖ ≤ 8 * T.gaugeL Cr (k + 1) ^ 3) →
      (∀ u ∈ Icc (T.pl.t k) s, T.vSt u (T.xc u) = 0) →
      (∀ εT εN LO LI : ℝ, 0 ≤ εT → 0 ≤ εN → 0 ≤ LO → 0 ≤ LI →
        (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt (T.pl.xi (k + 1))
          (-(ContinuousLinearMap.adjoint (fderiv ℝ (T.Vlt (k + 1) u) (T.nodeRel (k + 1) u)))
              (T.pl.xi (k + 1) u)) (Icc (T.pl.t k) s) u) →
        (∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt (T.pl.xi k)
              (-(ContinuousLinearMap.adjoint (Dk u)) (T.pl.xi k u)) (Icc (T.pl.t k) s) u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, Dk u = (deriv T.pl.ψ u) • Tower.Jop +
              (trk u) • ContinuousLinearMap.id ℝ R2 +
            (∑ j ∈ Finset.range k, (T.conjFactor j u * T.pl.Omega j u) •
              ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi j u)))
                (Layer.perp (Tower.unitVec (T.pl.xi j u)))) + Ek u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ‖Ek u‖ * (s - T.pl.t k) ≤ 1 / 2) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ‖fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
            (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T.pl.xi k u)))
                (Layer.perp (Tower.unitVec (T.pl.xi k u)))‖ ≤ εT) ∧
          (∀ u ∈ Icc (T.pl.t k) s, |inner ℝ (Tower.unitVec (T.pl.xi k u))
              ((fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
            (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T.pl.xi k u))) (Layer.perp (Tower.unitVec (T.pl.xi k u))))
            (Layer.perp (Tower.unitVec (T.pl.xi k u))))| ≤ εN) ∧
          (∀ u ∈ Icc (T.pl.t k) s, trk u = 0)) →
        εT * (s - T.pl.t k) * (T.pl.P k).gammaStar ≤ 1 / 2 →
        (∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k,
              |T.conjFactor j u * T.pl.Omega j u|) * (s - T.pl.t k) ≤ LO) →
        (∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) s) ∧
          (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt Λk |T.conjFactor k u *
              T.pl.Omega k u| (Icc (T.pl.t k) s) u) ∧ Λk s ≤ LI) →
        LO ≤ 4 → LI ≤ 13 / (T.pl.P (k + 1)).psi0 →
        εN * (s - T.pl.t k) * (1 + LO + LI) * (T.pl.P k).gammaStar ≤ 1 / 16 →
        (∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k, |T.conjFactor j u * T.pl.Omega j u| *
          |inner ℝ (Tower.unitVec (T.pl.xi j u)) (Layer.perp (Tower.unitVec (T.pl.xi k u)))|) * (s -
              T.pl.t k) ≤ 1 / 4) →
        (∀ u ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN k u‖ ∧
              ‖T.pl.xiN k u‖ ≤ 6.5 / (T.pl.P k).psi0) →
      T.NodeKinematics k s →
      (∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) s, T.cwt m u = 1) →
      (T.pl.P (k + 1)).psi0 ≤ (T.pl.P k).psi0 →
      (∀ u ∈ Icc 0 s, T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) →
      (Real.exp 1 ≤ T.pl.N (k + 1) ∧ 1 ≤ T.gaugeL Cr (k + 1) ∧ 0 < T.pl.sigmaFlat k ∧
        T.pl.sigmaFlat k ≤ T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 4) ∧
              T.pl.N k ^ 2 ≤ T.pl.N (k + 1)) →
      T.LnodeGrow Cgh (k + 1) (T.pl.tIn (k + 1)) s)) := by
  intro Cr
  refine ⟨fun β ↦ 2 * (1 + 3 * |Cr β| + |NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ|) + 3 + |Cr β| +
      (|CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + 1), ?_⟩
  intro Cgh hE₁
  refine ⟨fun β ↦
    max
      (max (((2 * (6 * |Cr β| + |NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ| + 1) / β) ^
        (6 * |Cr β| + |NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ| + 1) /
          (1 / (4 * (144 + 216 * |NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ|)))) ^ (2 / β))
      (((2 * (2 * (1 + 3 * |Cr β| + |NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ|) + 2 + |Cr β|) /
        (β / 4)) ^ (2 * (1 + 3 * |Cr β| + |NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ|) + 2 + |Cr β|) /
          (1 / (648 * Real.exp (4 + 3 / 2) * (|NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ| + 1)))) ^
            (2 / (β / 4))))
      (Real.exp (324 * Real.exp (4 + 3 / 2) * (|NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ| +
        |CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + 1))), ?_⟩
  intro T Cg k s hts hβ hthr _ hγCg _ htIn ht0 hera hord R hR hRH hsizes hRR' hV hvSt εT εN LO LI
      hεT0 hεN0 hLO0 hLI0 hT1g hstr
    hSt hbudO hΛk hLO4 hLI12 hSn hT3 hSW hkin hcw hψmono _ hbundle
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨hread1, hsite1, hnorm1, ⟨ωk1, hω0, hrem0⟩, hσb⟩ := hRR' R hR
  obtain ⟨Kc, hRH⟩ := hRH
  have hNk : 1 ≤ T.pl.N k := hRH.gauge.Nprev.1
  obtain ⟨Dk, Ek, trk, hT1, hDk, hEk, hT2t, hT2n, _⟩ := hstr
  obtain ⟨Λk, hΛ0, hΛm, hΛd, hΛL⟩ := hΛk
  obtain ⟨hNe, hγr1, -, -, -⟩ := hbundle
  set β := (T.pl.P (k + 1)).β with hβdef
  set Cs := CshRingOf g K hK Pr β (Cr β) χ₀ hχ
  set Cv := NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ
  set N := T.pl.N (k + 1) with hNdef
  have hpN : (T.pl.P (k + 1)).N = N := by rw [hNdef]; simp [Tower.TowerData.N]
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  set ℓ := Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hℓ0 : 0 < ℓ := by linarith
  have hΘ1 :
      (((2 * (6 * |Cr β| + |Cv| + 1) / β) ^ (6 * |Cr β| + |Cv| + 1) /
        (1 / (4 * (144 + 216 * |Cv|)))) ^ (2 / β)) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hthr
  have hΘ2 :
      (((2 * (2 * (1 + 3 * |Cr β| + |Cv|) + 2 + |Cr β|) / (β / 4)) ^
        (2 * (1 + 3 * |Cr β| + |Cv|) + 2 + |Cr β|) /
      (1 / (648 * Real.exp (4 + 3 / 2) * (|Cv| + 1)))) ^ (2 / (β / 4))) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hthr
  have hΘ3 : Real.exp (324 * Real.exp (4 + 3 / 2) * (|Cv| + |Cs| + 1)) ≤ N :=
    le_trans (le_max_right _ _) hthr
  have hℓ3'' : 324 * Real.exp (4 + 3 / 2) * (|Cv| + |Cs| + 1) ≤ ℓ := by
    rw [hℓ, ← Real.log_exp (324 * Real.exp (4 + 3 / 2) * (|Cv| + |Cs| + 1))]; exact Real.log_le_log
        (Real.exp_pos _) hΘ3
  have hℓ3' : 324 * Real.exp (4 + 3 / 2) * (|Cv| + 1) ≤ ℓ := by
    have : 0 ≤ Real.exp (4 + 3 / 2) * |Cs| := by positivity
    linarith
  have hℓCs : |Cs| ≤ ℓ := by
    have he : 1 ≤ Real.exp (4 + 3 / 2) := by have := Real.add_one_le_exp (4 + 3/2 : ℝ); linarith
    have h0 : 0 ≤ |Cv| + |Cs| + 1 := by positivity
    have h1 : 1 * (|Cv| + |Cs| + 1) ≤ Real.exp (4 + 3 / 2) * (|Cv| + |Cs| + 1) :=
      mul_le_mul_of_nonneg_right he h0
    have h2 : 0 ≤ Real.exp (4 + 3 / 2) * (|Cv| + |Cs| + 1) := by positivity
    linarith [abs_nonneg Cv]
  set γr := T.gaugeL Cr (k + 1) with hγrdef
  have hγr : γr = ℓ ^ (Cr β) := by rfl
  have hγrle : γr ≤ ℓ ^ |Cr β| := by
    rw [hγr]; exact Real.rpow_le_rpow_of_exponent_le hℓ1 (le_abs_self _)
  have hγstar : (T.pl.P (k + 1)).gammaStar ≤ γr := by
    have := hRH.gauge.gammaStar; rw [hγrdef]; unfold Tower.TowerData.gaugeL; exact this
  obtain ⟨hsw1, hsw2⟩ := hSW (T.pl.t k) ⟨le_rfl, hts⟩
  have hψposk : 0 < (T.pl.P k).psi0 := by
    have h : (0 : ℝ) < 6.5 / (T.pl.P k).psi0 := lt_of_lt_of_le (by positivity) (hsw1.trans hsw2)
    by_contra hc; push Not at hc
    have : 6.5 / (T.pl.P k).psi0 ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hc
    linarith
  have hψpos : 0 < (T.pl.P (k + 1)).psi0 := by
    have hu' : T.pl.t k ∈ Icc (T.pl.tIn (k + 1)) s := by rw [htIn]; exact ⟨le_rfl, hts⟩
    have h := (hRH.stretch (T.pl.t k) hu').2
    have h1 := (hRH.stretch (T.pl.t k) hu').1
    by_contra hc; push Not at hc
    have : 6.5 / (T.pl.P (k + 1)).psi0 ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hc
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    linarith
  set q := 6.5 * Real.sqrt 2 / (T.pl.P k).psi0 with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by cega
  have hqγk : q ≤ (T.pl.P k).gammaStar := by
    rw [hqdef]; unfold Layer.LayerParams.gammaStar
    rw [div_le_div_iff_of_pos_right hψposk]
    have : 6.5 * Real.sqrt 2 ≤ 6.5 * (3 / 2) := mul_le_mul_of_nonneg_left hs2 (by norm_num)
    linarith
  have hγkk1 : (T.pl.P k).gammaStar ≤ (T.pl.P (k + 1)).gammaStar := by
    unfold Layer.LayerParams.gammaStar
    exact div_le_div_of_nonneg_left (by norm_num) hψpos hψmono
  have hγk1 : 1 ≤ (T.pl.P k).gammaStar := by
    unfold Layer.LayerParams.gammaStar
    rw [le_div_iff₀ hψposk]
    have h := hsw1.trans hsw2
    rw [le_div_iff₀ hψposk] at h
    have h2 : (2/3 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    have h3 := mul_le_mul_of_nonneg_right h2 hψposk.le
    linarith
  have hqr : q ≤ γr := hqγk.trans (hγkk1.trans hγstar)
  have hγr0 : 0 ≤ γr := by linarith [hγr1]
  have hLIγ : LI ≤ 13 / 10 * γr := by
    refine hLI12.trans ?_
    have : 13 / (T.pl.P (k + 1)).psi0 = 13 / 10 * (T.pl.P (k + 1)).gammaStar := by
      unfold Layer.LayerParams.gammaStar; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hγstar (by norm_num)
  have hera0 : 0 ≤ s - T.pl.t k := by linarith
  have hNpow : ∀ x y : ℝ, x ≤ y → N ^ x ≤ N ^ y :=
    fun x y h ↦ Real.rpow_le_rpow_of_exponent_le hN1 h
  have hlogp : Real.log (T.pl.P (k + 1)).N = ℓ := by rw [hpN]
  have hγCgh : T.gaugeL Cgh (k + 1) = ℓ ^ Cgh β := by rfl
  have hq₀γ : 6.5 / (T.pl.P (k + 1)).psi0 ≤ γr := by
    have : 6.5 / (T.pl.P (k + 1)).psi0 ≤ (T.pl.P (k + 1)).gammaStar := by
      unfold Layer.LayerParams.gammaStar; exact div_le_div_of_nonneg_right (by norm_num) hψpos.le
    exact this.trans hγstar
  obtain ⟨hk1, hk2, hk3, hsmall, hfin, hCsγ, key, hε₂, hε₂0⟩ :=
    row13_growing_ring_s_lit3_4_aux_ledger N ℓ β γr |Cr β| Cv Cs LO LI εT εN
    (s - T.pl.t k) q (T.pl.P k).gammaStar (6.5 / (T.pl.P (k + 1)).psi0) (Cgh β) hN0 hN1 hℓ hℓ0 hℓ1
      hβ0 hβ1 (abs_nonneg _) hγr0 hγr1 hγrle
    hq0 hqr hqγk hγk1 (by positivity) hq₀γ hera0 hera hLO0 hLI0 hLO4 hLIγ hεT0 hεN0 hSt hSn hΘ1 hΘ2
      hℓ3' hℓCs hs2 (hE₁ β hβ0 hβ1)
  set S := N ^ (β / 2) * γr
  set Q := 6 * |Cv| * ℓ ^ |Cv|
  set Rad := N ^ (-2 + 9 / 4 * β)
  have hRad0 : 0 < Rad := Real.rpow_pos_of_pos hN0 _
  set ε := Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + 3 / 2 * β)
  set Bn := Cv * ℓ ^ Cv * 6 * S * N ^ (-2 + β / 2)
  set Lip := max (6 * S * (Cv * ℓ ^ Cv) * (N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * Rad)) 0
  have hLip0 : 0 ≤ Lip := le_max_right _ _
  set ωB := max (6 * S * N ^ (β / 2) * (Cv * ℓ ^ Cv)) 0
  have hωB0 : 0 ≤ ωB := le_max_right _ _
  set ε₂ := Real.sqrt 2 * Q * γr * ℓ ^ ((1 + 3 * |Cr β| + |Cv|) + 3) * N ^ (-2 + 2 * β)
  have hrem : ∀ u ∈ Icc (T.pl.t k) s, ∀ δ : R2, ‖δ‖ ≤ Rad →
      ‖Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u δ -
        Layer.vLayer K Pr (T.pl.P (k + 1)) R (T.pl.N k) χ₀ u 0 -
        (ωk1 u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi (k + 1) u)))
          (Layer.perp (Tower.unitVec (T.pl.xi (k + 1) u))) δ‖ ≤
        Lip * ‖δ‖ := by
    intro u hu δ hδ
    have h := hrem0 u hu δ hδ
    refine h.trans ?_
    have hδ0 := norm_nonneg δ
    have hsq : ‖δ‖ ^ 2 ≤ Rad * ‖δ‖ := by rw [sq]; exact mul_le_mul_of_nonneg_right hδ hδ0
    have hin : N ^ (-(3 / 2 * β)) * ‖δ‖ + N ^ (1 + β / 2) * ‖δ‖ ^ 2 ≤
        (N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * Rad) * ‖δ‖ := by
      have : N ^ (1 + β / 2) * ‖δ‖ ^ 2 ≤ N ^ (1 + β / 2) * (Rad * ‖δ‖) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hN0.le _)
      have e : (N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * Rad) * ‖δ‖ = N ^ (-(3 / 2 * β)) * ‖δ‖ +
          N ^ (1 + β / 2) * (Rad * ‖δ‖) := by ring
      rw [e]; linarith
    by_cases hc : 0 ≤ 6 * S * (Cv * ℓ ^ Cv)
    · calc 6 * S * (Cv * ℓ ^ Cv) * (N ^ (-(3 / 2 * β)) * ‖δ‖ + N ^ (1 + β / 2) * ‖δ‖ ^ 2)
          ≤ 6 * S * (Cv * ℓ ^ Cv) * ((N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * Rad) * ‖δ‖) :=
            mul_le_mul_of_nonneg_left hin hc
        _ = (6 * S * (Cv * ℓ ^ Cv) * (N ^ (-(3 / 2 * β)) + N ^ (1 + β / 2) * Rad)) * ‖δ‖ := by ring
        _ ≤ Lip * ‖δ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0
    · have hneg : 6 * S * (Cv * ℓ ^ Cv) *
          (N ^ (-(3 / 2 * β)) * ‖δ‖ + N ^ (1 + β / 2) * ‖δ‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le (by positivity)
      exact hneg.trans (by positivity)
  have hω : ∀ u ∈ Icc (T.pl.t k) s, |ωk1 u| ≤ ωB := fun u hu ↦ (hω0 u hu).trans (le_max_left _ _)
  have hstr1 : ∀ u ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN (k + 1) u‖ ∧
      ‖T.pl.xiN (k + 1) u‖ ≤ 6.5 / (T.pl.P (k + 1)).psi0 := by
    intro u hu
    have hu' : u ∈ Icc (T.pl.tIn (k + 1)) s := by rw [htIn]; exact hu
    have h := hRH.stretch u hu'
    rwa [← hR.xiN_eq u hu'] at h
  have hphase : ((T.pl.P (k + 1)).N * (6.5 / (T.pl.P (k + 1)).psi0) * ((8 * γr ^ 3) * Rad ^ 2) +
        (T.pl.P (k + 1)).N * (6.5 / (T.pl.P (k + 1)).psi0) * Bn) * (s - T.pl.t k) ≤
      T.pl.N (k + 1) ^ (-1 + T.betaL (k + 1)) * T.gaugeL Cgh (k + 1) := by
    rw [hpN, hγCgh]
    try rw [← hNdef]
    unfold Tower.TowerData.betaL
    try rw [← hβdef]
    exact key
  have hε₂' : ωB * (((T.pl.P (k + 1)).N * (6.5 / (T.pl.P (k + 1)).psi0) * ((8 * γr ^ 3) * Rad ^ 2) +
        (T.pl.P (k + 1)).N * (6.5 / (T.pl.P (k + 1)).psi0) * Bn) * (s - T.pl.t k)) *
        ((T.pl.P (k + 1)).N * (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ ε₂ := by
    rw [hpN]
    exact hε₂
  have hfin' : (3 + LO + LI) * q * Real.exp (4 + 3 / 2) * (ε + ε₂) * (s - T.pl.t k) ≤
      T.pl.N (k + 1) ^ (-2 + 2 * T.betaL (k + 1)) * T.gaugeL Cgh (k + 1) := by
    rw [hγCgh, ← hNdef]; unfold Tower.TowerData.betaL; rw [← hβdef]; exact hfin
  have hparked : T.LandedR (k + 1) → T.pl.t (k + 1) ≤ s → ∀ u ∈ Icc (T.pl.tIn (k + 1)) s,
      ‖T.vNode (k + 1) u‖ ≤ T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^
        (-2 + 3 / 2 * T.betaL (k + 1)) * T.gaugeL Cgh (k + 1) ∧
      |inner ℝ (T.xiHat (k + 1) u) (T.vNode (k + 1) u)| ≤ T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^
          (-2 + T.betaL (k + 1) / 2) * T.gaugeL Cgh (k + 1) ∧
      |inner ℝ (T.xiHat (k + 1) u) (T.vNode (k + 1) u)| ≤ T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^
          (-2 + T.betaL (k + 1)) * T.gaugeL Cgh (k + 1) := by
    intro hL hpark u hu
    obtain ⟨R'', hR'', tv, hout, hσid, -, -, -, hread2, -⟩ := hsizes hL hpark
    simp only [Nat.add_sub_cancel] at hout hσid hread2
    have huB : u ∈ Icc (T.nbg (k + 1) s).tIn (T.nbg (k + 1) s).τ := by
      change u ∈ Icc (T.pl.tIn (k + 1)) s; exact hu
    have hvN : T.vNode (k + 1) u = Layer.vLayer K Pr (T.pl.P (k + 1)) R'' (T.pl.N k) χ₀ u 0 := by
      unfold Tower.TowerData.vNode; rw [hread2 u hu, sub_self]
    have hσf : Layer.sigmaNext κc Pr (T.pl.P (k + 1)) R'' (T.pl.N k) (T.pl.t (k + 1)) =
        T.pl.sigmaFlat (k + 1) := hσid hpark
    have hσf0 : 0 ≤ T.pl.sigmaFlat (k + 1) := by rw [← hσf]; exact Real.sqrt_nonneg _
    have hxg2 : R''.xi (T.pl.P (k + 1)).N u = T.pl.xi (k + 1) u := by
      change (T.pl.P (k + 1)).N • R''.xiN u = T.pl.N (k + 1) • T.pl.xiN (k + 1) u
      rw [hR''.xiN_eq u hu]
      congr 1
    have hxh : T.xiHat (k + 1) u =
        (‖R''.xi (T.pl.P (k + 1)).N u‖)⁻¹ • R''.xi (T.pl.P (k + 1)).N u := by
      unfold Tower.TowerData.xiHat Tower.TowerData.Nprime; rw [hxg2]
    have h1 := hout.site_vel u huB
    have h2 := hout.node_vel_normal u huB 0 (by rw [norm_zero]; exact Real.rpow_nonneg hN0.le _)
    simp only [← hβdef] at h1 h2
    rw [hσf, hpN] at h1 h2
    rw [hvN, hxh, ← hNdef]
    unfold Tower.TowerData.betaL; rw [← hβdef]
    have hCsγ' : Cs * ℓ ^ Cs ≤ ℓ ^ Cgh β := hCsγ
    have hx1 : N ^ (-2 + 3 * β / 2) = N ^ (-2 + 3 / 2 * β) := by ring_nf
    have hx2 : N ^ (-2 + β / 2) ≤ N ^ (-2 + β) := hNpow _ _ (by linarith only [hβ0])
    try rw [← hℓ] at h1 h2
    try rw [hγCgh]
    refine ⟨?_, ?_, ?_⟩
    · calc ‖Layer.vLayer K Pr (T.pl.P (k + 1)) R'' (T.pl.N k) χ₀ u 0‖ ≤
            Cs * ℓ ^ Cs * T.pl.sigmaFlat (k + 1) * N ^ (-2 + 3 * β / 2) := h1
        _ = T.pl.sigmaFlat (k + 1) * N ^ (-2 + 3 / 2 * β) * (Cs * ℓ ^ Cs) := by rw [hx1]; ring
        _ ≤ T.pl.sigmaFlat (k + 1) * N ^ (-2 + 3 / 2 * β) * ℓ ^ Cgh β :=
            mul_le_mul_of_nonneg_left hCsγ' (mul_nonneg hσf0 (Real.rpow_nonneg hN0.le _))
    · calc |inner ℝ ((‖R''.xi (T.pl.P (k + 1)).N u‖)⁻¹ • R''.xi (T.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T.pl.P (k + 1)) R'' (T.pl.N k) χ₀ u 0)|
          ≤ Cs * ℓ ^ Cs * T.pl.sigmaFlat (k + 1) * N ^ (-2 + β / 2) := h2
        _ = T.pl.sigmaFlat (k + 1) * N ^ (-2 + β / 2) * (Cs * ℓ ^ Cs) := by ring
        _ ≤ T.pl.sigmaFlat (k + 1) * N ^ (-2 + β / 2) * ℓ ^ Cgh β :=
            mul_le_mul_of_nonneg_left hCsγ' (mul_nonneg hσf0 (Real.rpow_nonneg hN0.le _))
    · calc |inner ℝ ((‖R''.xi (T.pl.P (k + 1)).N u‖)⁻¹ • R''.xi (T.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T.pl.P (k + 1)) R'' (T.pl.N k) χ₀ u 0)|
          ≤ Cs * ℓ ^ Cs * T.pl.sigmaFlat (k + 1) * N ^ (-2 + β / 2) := h2
        _ = T.pl.sigmaFlat (k + 1) * N ^ (-2 + β / 2) * (Cs * ℓ ^ Cs) := by ring
        _ ≤ T.pl.sigmaFlat (k + 1) * N ^ (-2 + β / 2) * ℓ ^ Cgh β :=
            mul_le_mul_of_nonneg_left hCsγ' (mul_nonneg hσf0 (Real.rpow_nonneg hN0.le _))
        _ ≤ T.pl.sigmaFlat (k + 1) * N ^ (-2 + β) * ℓ ^ Cgh β :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hσf0)
              (Real.rpow_nonneg hℓ0.le _)
  have hV' : ∀ u ∈ Icc (T.pl.t k) s, ∀ x ∈ Metric.closedBall (0 : R2) (2 * Rad),
      DifferentiableAt ℝ (T.Vlt (k + 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt (k + 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt (k + 1) u)) x‖ ≤ 8 * γr ^ 3 := by
    intro u hu x hx
    have h := hV u hu x hx
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  have hN1p : 1 ≤ (T.pl.P (k + 1)).N := by rw [hpN]; exact hN1
  have hG₂0 : 0 ≤ 8 * γr ^ 3 := by positivity
  have hvelP := fun hL hp u hu ↦ (hparked hL hp u hu).1
  have hvnP := fun hL hp u hu ↦ (hparked hL hp u hu).2.1
  have hvnP' := fun hL hp u hu ↦ (hparked hL hp u hu).2.2
  have hfinal : T.LnodeGrow Cgh (k + 1) (T.pl.tIn (k + 1)) s :=
    row13_growing_ring_s_lit3_4_aux_assemble K χ₀ Cgh T k s hts htIn ht0 hord hNk hN1p hkin hcw
    R hR Rad ε Bn hRad0 hread1 hsite1 hnorm1 hvelP hvnP hvnP'
    Lip ωB ε₂ hLip0 hωB0 ωk1 hω hrem (8 * γr ^ 3) hG₂0 hV' hvSt εT εN LO LI hεT0 hεN0 hLO0
      hLI0 Dk Ek trk Λk
    hT1 hDk hEk hT2t hT2n hbudO hΛ0 hΛm hΛd hΛL hT3 hSW hT1g hstr1 hphase hε₂' hε₂0 hk1 hk2
      hk3 hsmall hfin'
  exact hfinal

end Tower
end EulerBlowup.Ring
