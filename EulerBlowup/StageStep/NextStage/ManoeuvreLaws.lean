/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.StageStep.Landing.Prefix.DressingBounds
import EulerBlowup.StageStep.NextStage.Drive.WindowEstimates
import EulerBlowup.TowerEstimates.Inputs.Construction

public import EulerBlowup.StageStep.NextStage.ManoeuvreLaws.Laws

/-!
# The dressing errors of the ring manoeuvre

`manR_eps` bounds the three multiplicative errors `e1`, `e2`, `e3` of the dressing during the
manoeuvre, by `1.41·10⁻³` for `k = 1` and by `7.4·10⁻⁴` for later stages. The pointwise rates of
`log Agrad k` and of the normalised frequency `log khat k` are bounded by the own feed, the fan sum
over the older layers and the jet errors, and integrated over the manoeuvre they put each error in
its window. The laws `manR_laws`, `manR_AgradHalf` and `manR_conjChild` are in
`EulerBlowup.StageStep.NextStage.ManoeuvreLaws.Laws`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Rate bound for `log Agrad k`: with the fan of angles in order and the budget condition, its
derivative `r` at `u` satisfies `|r| len ≤ Bud`. -/
private theorem manR_eps_s_pot_0_aux_rateA {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (k : ℕ) (eps : ℕ → ℝ) {S : Set ℝ} {u δ X len Bud θ' : ℝ}
    (B : R2 →L[ℝ] R2)
    (hS : S ∈ 𝓝 u)
    (hξ : HasDerivWithinAt (T.pl.xiN k) (-(ContinuousLinearMap.adjoint B (T.pl.xiN k u))) S u)
    (hB : ‖B - T.pl.Dlt k u‖ ≤ δ)
    (hΘ : HasDerivWithinAt (T.pl.Theta k) θ' S u) (hΘ0 : T.pl.Theta k u ≠ 0)
    (hX : |θ' / T.pl.Theta k u| ≤ X)
    (hN : 0 < T.pl.N k) (h0 : T.pl.xiN k u ≠ 0)
    (hjets : ∀ i < k, SiteJetBoundsRing T eps i u) (heps : ∀ i < k, 0 ≤ eps i)
    (hσ : ∀ i < k, T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (k - 1))
    (hφk : T.pl.phiAng k u ∈ Ioo 0 Real.pi)
    (hang : ∀ i < k, T.pl.xiN i u ≠ 0 ∧ T.pl.phiAng i u ∈ Ioo 0 Real.pi ∧
      T.pl.phiAng k u ≤ T.pl.phiAng i u ∧ T.pl.phiAng i u - T.pl.phiAng k u ≤ Real.pi / 2)
    (hΩ : ∀ i < k, 0 ≤ T.pl.Omega i u) (hlen : 0 ≤ len)
    (hbud : (X + Real.exp 1e-7 * (∑ i ∈ Finset.range k,
      T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng k u)) +
        (1.84 * TowerEstimates.epsUpTo eps k * T.pl.sigmaFlat (k - 1) + δ)) * len ≤ Bud) :
    ∃ r, HasDerivAt (fun s ↦ Real.log (T.pl.Agrad k s)) r u ∧ |r| * len ≤ Bud := by
  have hc : ∀ i < k, 0 < T.conjFactor i u := fun i hi ↦
    lt_of_lt_of_le (Real.exp_pos _) (hjets i hi).conj.1
  have hvelc : ∀ i < k, ‖fderiv ℝ (T.pl.uL i u) 0 -
      (T.conjFactor i u * T.pl.Omega i u) • ContinuousLinearMap.smulRight
        (innerSL ℝ (‖T.pl.xi i u‖⁻¹ • T.pl.xi i u))
        (Layer.perp (‖T.pl.xi i u‖⁻¹ • T.pl.xi i u))‖ ≤ eps i * T.pl.sigmaFlat i :=
          fun i hi ↦ (hjets i hi).vel
  obtain ⟨r, hr, hlo, hhi⟩ :=
    KC10_logAgrad_rate_bounds_hat T k eps (fun i ↦ T.conjFactor i u) B hξ hB hΘ hΘ0 hN h0 hjets heps
    hc hvelc hσ hφk hang hΩ
  refine ⟨r, hr.hasDerivAt hS, ?_⟩
  have hsin : ∀ i ∈ Finset.range k, 0 ≤
      T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng k u) := by
    intro i hi
    obtain ⟨-, -, h3, h4⟩ := hang i (Finset.mem_range.1 hi)
    exact mul_nonneg (hΩ i (Finset.mem_range.1 hi))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
  have hsumc : (∑ i ∈ Finset.range k,
      T.conjFactor i u * T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng k u)) ≤
      Real.exp 1e-7 * ∑ i ∈ Finset.range k,
        T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng k u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hjets i (Finset.mem_range.1 hi)).conj.2 (hsin i hi)
  have hsumc0 : 0 ≤ ∑ i ∈ Finset.range k,
      T.conjFactor i u * T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng k u) :=
    Finset.sum_nonneg fun i hi ↦ by
      rw [mul_assoc]; exact mul_nonneg (hc i (Finset.mem_range.1 hi)).le (hsin i hi)
  have hXb := abs_le.1 hX
  have habs : |r| ≤ X + Real.exp 1e-7 * (∑ i ∈ Finset.range k,
      T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng k u)) +
      (1.84 * TowerEstimates.epsUpTo eps k * T.pl.sigmaFlat (k - 1) + δ) := by
    rw [abs_le]; constructor <;> linarith
  exact (mul_le_mul_of_nonneg_right habs hlen).trans hbud

/-- Pointwise rate of `log Agrad k`: its derivative is at most `X` plus the fan sum
`∑ Omega i sin (phiAng i - phiAng k)` plus the jet error, up to the factor `exp (10⁻⁷)`. -/
private theorem manR_eps_s_pot_0_aux_rateA0 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (k : ℕ) (eps : ℕ → ℝ) {S : Set ℝ} {u δ X θ' : ℝ} (B : R2 →L[ℝ] R2)
    (hS : S ∈ 𝓝 u)
    (hξ : HasDerivWithinAt (T.pl.xiN k) (-(ContinuousLinearMap.adjoint B (T.pl.xiN k u))) S u)
    (hB : ‖B - T.pl.Dlt k u‖ ≤ δ)
    (hΘ : HasDerivWithinAt (T.pl.Theta k) θ' S u) (hΘ0 : T.pl.Theta k u ≠ 0)
    (hX : |θ' / T.pl.Theta k u| ≤ X)
    (hN : 0 < T.pl.N k) (h0 : T.pl.xiN k u ≠ 0)
    (hjets : ∀ i < k, SiteJetBoundsRing T eps i u) (heps : ∀ i < k, 0 ≤ eps i)
    (hσ : ∀ i < k, T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (k - 1))
    (hφk : T.pl.phiAng k u ∈ Ioo 0 Real.pi)
    (hang : ∀ i < k, T.pl.xiN i u ≠ 0 ∧ T.pl.phiAng i u ∈ Ioo 0 Real.pi ∧
      T.pl.phiAng k u ≤ T.pl.phiAng i u ∧ T.pl.phiAng i u - T.pl.phiAng k u ≤ Real.pi / 2)
    (hΩ : ∀ i < k, 0 ≤ T.pl.Omega i u) :
    ∃ r, HasDerivAt (fun s ↦ Real.log (T.pl.Agrad k s)) r u ∧
      |r| ≤ X + Real.exp 1e-7 * (∑ i ∈ Finset.range k,
          T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng k u)) +
        (1.84 * TowerEstimates.epsUpTo eps k * T.pl.sigmaFlat (k - 1) + δ) := by
  obtain ⟨r, hr, hb⟩ := manR_eps_s_pot_0_aux_rateA T k eps B hS hξ hB hΘ hΘ0 hX hN h0 hjets heps hσ
      hφk hang hΩ zero_le_one
    (Bud := (X + Real.exp 1e-7 * (∑ i ∈ Finset.range k,
      T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng k u)) +
        (1.84 * TowerEstimates.epsUpTo eps k * T.pl.sigmaFlat (k - 1) + δ))) (by rw [mul_one])
  exact ⟨r, hr, by rwa [mul_one] at hb⟩

/-- Two windows for a relative error: from `-Bud ≤ x ≤ 1 / (1 - Bud) - 1`, `Bud ≤ 0.00139` gives
`|x| ≤ 0.0014` and `Bud ≤ 7.35·10⁻⁴` gives `|x| ≤ 7.36·10⁻⁴`. -/
private theorem manR_eps_s_pot_0_aux_windows (x Bud : ℝ) (hlo : -Bud ≤ x)
    (hhi : x ≤ 1 / (1 - Bud) - 1)
    (hBud0 : 0 < Bud) :
    (Bud ≤ 0.00139 → |x| ≤ 0.0014) ∧ (Bud ≤ 7.35e-4 → |x| ≤ 7.36e-4) := by
  constructor
  · intro hB
    have h1 : (1 : ℝ) / (1 - Bud) ≤ 1 / (1 - 0.00139) := by cega
    rw [abs_le]; constructor <;> linarith
  · intro hB
    have h1 : (1 : ℝ) / (1 - Bud) ≤ 1 / (1 - 7.35e-4) := by cega
    rw [abs_le]; constructor <;> linarith

/-- A rate bound `|f'| (U - ms) ≤ Bud` on `(ms, u)` gives `|f u - f ms| ≤ Bud`. -/
private theorem manR_eps_s_pot_0_aux_inc (f : ℝ → ℝ) (ms u U Bud : ℝ) (hmsu : ms ≤ u) (huU : u ≤ U)
    (hBud : 0 ≤ Bud)
    (hcont : ContinuousOn f (Icc ms u))
    (hrate : ∀ s ∈ Ioo ms u, ∃ r, HasDerivAt f r s ∧ |r| * (U - ms) ≤ Bud) :
    |f u - f ms| ≤ Bud := by
  rcases eq_or_lt_of_le hmsu with heq | hlt
  · rw [← heq, sub_self, abs_zero]; exact hBud
  have hlen : 0 < U - ms := by linarith
  have hd : ∀ s ∈ Ioo ms u, ∃ r, HasDerivAt f r s ∧ -(Bud / (U - ms)) ≤ r ∧ r ≤ Bud / (U - ms) := by
    intro s hs
    obtain ⟨r, hr, hrb⟩ := hrate s hs
    have : |r| ≤ Bud / (U - ms) := by rw [le_div_iff₀ hlen]; exact hrb
    exact ⟨r, hr, (abs_le.1 this).1, (abs_le.1 this).2⟩
  obtain ⟨h1, h2⟩ := TowerEstimates.increment_of_rate f ms u _ _ hcont hd u ⟨hlt.le, le_rfl⟩
  have hfrac : Bud / (U - ms) * (u - ms) ≤ Bud := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlen]; nlinarith
  rw [abs_le]; constructor <;> nlinarith

/-- For `|L| ≤ Bud < 1`, `exp L ∈ [1 - Bud, 1 / (1 - Bud)]`. -/
private theorem manR_eps_s_pot_0_aux_env (L Bud : ℝ) (hBud0 : 0 < Bud) (hBud1 : Bud < 1)
    (hL : |L| ≤ Bud) :
    1 - Bud ≤ Real.exp L ∧ Real.exp L ≤ 1 / (1 - Bud) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hL
  have hexpB : Real.exp Bud ≤ 1 / (1 - Bud) :=
    (Real.exp_bound_div_one_sub_of_interval' (x := Bud) hBud0 hBud1).le
  exact ⟨by linarith [Real.add_one_le_exp L], (Real.exp_le_exp.2 h2).trans hexpB⟩

/-- Multiplying a relative error `w` by factors within `10⁻⁶` and `1.1·10⁻⁷` of 1 keeps it within
`1.41·10⁻³` (for `w ≤ 1.408·10⁻³`) or `7.4·10⁻⁴` (for `w ≤ 7.38·10⁻⁴`). -/
private theorem manR_eps_s_pot_0_aux_slot (x c d w : ℝ) (hx : |x - 1| ≤ w) (hc : |c - 1| ≤ 1e-6)
    (hd : |d - 1| ≤ 1.1e-7) :
    (w ≤ 1.408e-3 → |c * d * x - 1| ≤ 1.41e-3) ∧ (w ≤ 7.38e-4 → |c * d * x - 1| ≤ 7.4e-4) := by
  have hca : |c| ≤ 1 + 1e-6 := by have := abs_sub_abs_le_abs_sub c 1; rw [abs_one] at this; linarith
  have hda : |d| ≤ 1 + 1.1e-7 := by
    have := abs_sub_abs_le_abs_sub d 1; rw [abs_one] at this; linarith
  have e : c * d * x - 1 = c * d * (x - 1) + c * (d - 1) + (c - 1) := by ring
  have h1 : |c * d * (x - 1)| ≤ (1 + 1e-6) * (1 + 1.1e-7) * w := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hca hda (abs_nonneg _) (by norm_num)) hx
        (abs_nonneg _) (by norm_num)
  have h2 : |c * (d - 1)| ≤ (1 + 1e-6) * 1.1e-7 := by
    rw [abs_mul]; exact mul_le_mul hca hd (abs_nonneg _) (by norm_num)
  have key : |c * d * x - 1| ≤ (1 + 1e-6) * (1 + 1.1e-7) * w + (1 + 1e-6) * 1.1e-7 + 1e-6 := by
    rw [e]
    calc |c * d * (x - 1) + c * (d - 1) + (c - 1)| ≤ |c * d * (x - 1)| + |c * (d - 1)| + |c - 1| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ _ := by linarith
  constructor <;> intro hwle <;> nlinarith [key, hwle]

/-- A relative error `|x / k0 - 1| ≤ 0.0014` with `k0 ∈ [0.993, 1.0001]` puts `x` in
`[0.991, 1.002]`. -/
private theorem manR_eps_s_pot_0_aux_khatWin (x k0 : ℝ) (hk0lo : 0.993 ≤ k0) (hk0hi : k0 ≤ 1.0001)
    (hx : |x / k0 - 1| ≤ 0.0014) :
    0.991 ≤ x ∧ x ≤ 1.002 := by
  have hk0 : 0 < k0 := by linarith
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hq1 : (1 - 0.0014) * k0 ≤ x := by
    have := (le_div_iff₀ hk0).1 (show 1 - 0.0014 ≤ x / k0 by linarith)
    linarith
  have hq2 : x ≤ (1 + 0.0014) * k0 := by
    have := (div_le_iff₀ hk0).1 (show x / k0 ≤ 1 + 0.0014 by linarith)
    linarith
  constructor <;> nlinarith

/-- Numerical step for the second dressing error: `y` in the envelope, `|r| ≤ 2.1·10⁻⁵` and
`|d - 1| ≤ 10⁻⁶` give `|y (1 - r) d - 1| ≤ 1.41·10⁻³` or `7.4·10⁻⁴` in the two budget regimes. -/
private theorem manR_eps_s_pot_0_aux_e2num (y r d Bud : ℝ) (hBud0 : 0 < Bud) (hylo : 1 - Bud ≤ y)
    (hyhi : y ≤ 1 / (1 - Bud))
    (hr : |r| ≤ 2.1e-5) (hd : |d - 1| ≤ 1e-6) :
    (Bud ≤ 1.302e-3 → |y * (1 - r) * d - 1| ≤ 1.41e-3) ∧
    (Bud ≤ 7.02e-4 → |y * (1 - r) * d - 1| ≤ 7.4e-4) := by
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  constructor
  · intro hB
    have hy1 : y ≤ 1 / (1 - 1.302e-3) :=
      hyhi.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    rw [abs_le]; constructor <;>
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ 1 - r by linarith)]
  · intro hB
    have hy1 : y ≤ 1 / (1 - 7.02e-4) :=
      hyhi.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    rw [abs_le]; constructor <;>
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ 1 - r by linarith)]

/-- Bound on the feed term: `|c (-⟨perp ξ, G⟩ / ‖ξ‖²) Ω / Θ| ≤ c (‖Gs‖ + R) |Ω| / (|Θ| ‖ξ‖)` when
`‖G - Gs‖ ≤ R`. -/
private theorem manR_eps_s_pot_0_aux_feed (ξ G Gs : R2) (Θ Ω c R : ℝ) (hξ : ξ ≠ 0)
    (hΘ : Θ ≠ 0) (hc : 0 ≤ c)
    (hR : ‖G - Gs‖ ≤ R) :
    |c * (-(inner ℝ (Layer.perp ξ) G) / ‖ξ‖ ^ 2) * Ω / Θ| ≤
        c * ((‖Gs‖ + R) * |Ω| / (|Θ| * ‖ξ‖)) := by
  have hx : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hΘ' : 0 < |Θ| := abs_pos.2 hΘ
  have hG : ‖G‖ ≤ ‖Gs‖ + R := by
    have := norm_add_le Gs (G - Gs); rw [add_sub_cancel] at this; linarith
  have hin : |inner ℝ (Layer.perp ξ) G| ≤ ‖ξ‖ * (‖Gs‖ + R) := by
    calc _ ≤ ‖Layer.perp ξ‖ * ‖G‖ := abs_real_inner_le_norm _ _
      _ = ‖ξ‖ * ‖G‖ := by rw [Tower.frame2D_facts_aux_norm_perp]
      _ ≤ _ := mul_le_mul_of_nonneg_left hG hx.le
  rw [show c * (-(inner ℝ (Layer.perp ξ) G) / ‖ξ‖ ^ 2) * Ω / Θ =
      c * ((-(inner ℝ (Layer.perp ξ) G)) * Ω / (Θ * ‖ξ‖ ^ 2)) by
    field_simp]
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos (pow_pos hx 2),
      div_le_div_iff₀ (mul_pos hΘ' (pow_pos hx 2)) (mul_pos hΘ' hx)]
  calc |inner ℝ (Layer.perp ξ) G| * |Ω| * (|Θ| * ‖ξ‖) ≤
        (‖ξ‖ * (‖Gs‖ + R)) * |Ω| * (|Θ| * ‖ξ‖) := by gcongr
    _ = (‖Gs‖ + R) * |Ω| * (|Θ| * ‖ξ‖ ^ 2) := by ring

/-- With `|C| ≤ 7` for `C = ψ₀ ⟨ξ, u⟩ / ⟨perp ξ, u⟩`, the length of `ξ` is at most
`(8 / ψ₀) ⟨perp ξ, u⟩`. -/
private theorem manR_eps_s_pot_0_aux_xiOverK (ξ u : R2) (hu : ‖u‖ = 1) (ψ₀ C : ℝ) (hψ : 0 < ψ₀)
    (hψ1 : ψ₀ ≤ 1) (hC : |C| ≤ 7)
    (hD : 0 < inner ℝ (Layer.perp ξ) u) (hCdef : C = ψ₀ * inner ℝ ξ u / inner ℝ (Layer.perp ξ) u) :
    ‖ξ‖ ≤ (8 / ψ₀) * inner ℝ (Layer.perp ξ) u := by
  set D := inner ℝ (Layer.perp ξ) u with hDdef
  set E := inner ℝ ξ u with hEdef
  have hE : ψ₀ * E = C * D := by rw [hCdef]; field_simp
  have hEabs : |E| * ψ₀ ≤ 7 * D := by
    have h1 : |ψ₀ * E| ≤ 7 * D := by
      rw [hE, abs_mul, abs_of_pos hD]; exact mul_le_mul_of_nonneg_right hC hD.le
    rwa [abs_mul, abs_of_pos hψ, mul_comm] at h1
  have hsq : ‖ξ‖ ^ 2 = E ^ 2 + D ^ 2 := by
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← BoussinesqBlowup.normSq_coord, hu]; norm_num
    rw [hEdef, hDdef, BoussinesqBlowup.normSq_coord, BoussinesqBlowup.inner_coord,
        BoussinesqBlowup.inner_coord,
      (Tower.frame2D_facts_aux_perp_coord ξ).1, (Tower.frame2D_facts_aux_perp_coord ξ).2]
    nlinarith [hu2]
  have hψ8 : 0 < 8 / ψ₀ := by positivity
  have hrhs : 0 ≤ (8 / ψ₀) * D := mul_nonneg hψ8.le hD.le
  have h1 : (|E| * ψ₀) ^ 2 ≤ (7 * D) ^ 2 := pow_le_pow_left₀ (by positivity) hEabs 2
  have h2 : ψ₀ ^ 2 ≤ 1 := by nlinarith
  have hgoal : (E ^ 2 + D ^ 2) * ψ₀ ^ 2 ≤ (8 * D) ^ 2 := by
    rw [mul_pow, sq_abs] at h1; nlinarith [sq_nonneg D, sq_nonneg E]
  have hsq2 : ‖ξ‖ ^ 2 ≤ (8 / ψ₀ * D) ^ 2 := by
    rw [hsq, show (8 / ψ₀ * D) ^ 2 = (8 * D) ^ 2 / ψ₀ ^ 2 by field_simp,
        le_div_iff₀ (by positivity)]
    exact hgoal
  exact (pow_le_pow_iff_left₀ (norm_nonneg ξ) hrhs two_ne_zero).1 hsq2

/-- Tail term of the amplitude rate over the manoeuvre: `(δM + 6.7 δM σ) L ≤ 5·10⁻¹⁰`. -/
private theorem manR_eps_s_pot_0_aux_tailA (δM ψ σ L : ℝ) (hψ : 0 < ψ) (hσ : 316 ≤ σ)
    (hδ : δM ≤ 1e-12 * ψ) (hδ0 : 0 ≤ δM)
    (hL0 : 0 ≤ L) (hlen : L * (ψ * σ) ≤ 3.8) : (δM + 6.7 * δM * σ) * L ≤ 5e-10 := by
  have hP : δM * (L * (ψ * σ)) ≤ 1e-12 * ψ * 3.8 := by
    have := mul_le_mul hδ hlen (by positivity) (by positivity); linarith
  have h1 : δM * L * σ ≤ 3.8e-12 := by nlinarith
  have h2 : δM * L ≤ 3.8e-12 / 316 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [mul_nonneg (mul_nonneg hδ0 hL0)
        (by linarith : (0 : ℝ) ≤ σ - 316)]
  nlinarith

/-- Tail term of the frequency rate over the manoeuvre: `(7 / ψ + 2) δM L ≤ 5·10⁻¹³`. -/
private theorem manR_eps_s_pot_0_aux_tailD (δM ψ σ s1 L : ℝ) (hψ : 0 < ψ) (hψ1 : ψ ≤ 1 / 100)
    (hδ : δM ≤ 1e-14 * ψ * (ψ * s1))
    (hs1 : s1 ≤ 1.07 * σ) (hL0 : 0 ≤ L) (hlen : L * (ψ * σ) ≤ 3.8) :
      (7 / ψ + 2) * δM * L ≤ 5e-13 := by
  have hδ' : δM ≤ 1.07e-14 * ψ * (ψ * σ) := by nlinarith [mul_pos hψ hψ]
  have hq : (7 / ψ + 2) * δM * L ≤ (7 / ψ + 2) * (1.07e-14 * ψ * (ψ * σ)) * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ' (by positivity)) hL0
  have hre : (7 / ψ + 2) * (1.07e-14 * ψ * (ψ * σ)) * L =
      (7 + 2 * ψ) * 1.07e-14 * (L * (ψ * σ)) := by
    grind
  rw [hre] at hq
  have : (7 + 2 * ψ) * 1.07e-14 * (L * (ψ * σ)) ≤ (7 + 2 * (1 / 100)) * 1.07e-14 * 3.8 := by
    nlinarith
  linarith

/-- Integrates a split rate bound: `r ≤ e F + t` with `F L ≤ B` and `t L ≤ τ` gives `r L ≤ e B +
τ`. -/
private theorem manR_eps_s_pot_0_aux_combine (r e F t L B τ : ℝ) (hr : r ≤ e * F + t)
    (hF : F * L ≤ B)
    (ht : t * L ≤ τ)
    (he : 0 ≤ e) (hL : 0 ≤ L) : r * L ≤ e * B + τ := by nlinarith

/-- Drops a nonnegative term from a budget: `(F + X) L ≤ B` with `F, L ≥ 0` gives `X L ≤ B`. -/
private theorem manR_eps_s_pot_0_aux_dropFan (F X L B : ℝ) (h : (F + X) * L ≤ B)
    (hF : 0 ≤ F) (hL : 0 ≤ L) :
    X * L ≤ B := by
  nlinarith

/-- The residual share of the second dressing error is tiny: `δM / (A K) ξn ≤ 1.6·10⁻¹¹`. -/
private theorem manR_eps_s_pot_0_aux_rshare (δM A K ξn ψ : ℝ) (hA : 1 / 2 ≤ A) (hK : 0 < K)
    (hξ : ξn ≤ 8 / ψ * K) (hδ : δM ≤ 1e-12 * ψ)
    (hδ0 : 0 ≤ δM) (hψ : 0 < ψ) : δM / (A * K) * ξn ≤ 1.6e-11 := by
  have h1 : δM / (A * K) * ξn ≤ δM / (A * K) * (8 / ψ * K) :=
    mul_le_mul_of_nonneg_left hξ (by positivity)
  have h2 : δM / (A * K) * (8 / ψ * K) = 8 * δM / (ψ * A) := by field_simp
  have h3 : 8 * δM / (ψ * A) ≤ 8 * (1e-12 * ψ) / (ψ * (1 / 2)) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) (mul_le_mul_of_nonneg_left hA hψ.le)
  have h4 : 8 * (1e-12 * ψ) / (ψ * (1 / 2)) = 1.6e-11 := by field_simp; ring
  linarith [h1, h2, h3, h4]

/-- Pointwise rate of `log Agrad k` during the manoeuvre: at most `exp (10⁻⁷)` times the own feed
`‖Glt k‖ |Omega k| / Agrad k`, the fan sum and the jet error, plus `δM + 6.7 δM sigmaFlat k`. -/
private theorem manR_eps_s_pot_0_aux_rateAt {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : Tower.TowerData g κc Pr) (k : ℕ)
    (eps : ℕ → ℝ) (s a b' δM : ℝ) (hab : a < s ∧ s < b')
    (htrk : HasDerivWithinAt (T'.pl.xiN k)
      (-(ContinuousLinearMap.adjoint ((T'.nbg k s).D s) (T'.pl.xiN k s))) (Icc a b') s)
    (hEk : ‖(T'.nbg k s).D s - T'.pl.Dlt k s‖ ≤ δM)
    (hΘd : HasDerivAt (T'.pl.Theta k)
      (T'.conjFactor k s *
        (-(inner ℝ (perp (T'.pl.xi k s)) ((T'.nbg k s).G s)) / ‖T'.pl.xi k s‖ ^ 2) *
        T'.pl.Omega k s) s)
    (hGk : ‖(T'.nbg k s).G s - T'.pl.Glt k s‖ ≤ δM) (hcpos : 0 < T'.conjFactor k s)
    (hconjk : |T'.conjFactor k s - 1| ≤ 1e-11)
    (hjets : ∀ i < k, SiteJetBoundsRing T' eps i s)
    (hlad : ∀ i, i < k → 0 ≤ eps i ∧ T'.pl.sigmaFlat i ≤ T'.pl.sigmaFlat (k - 1))
    (hfan_s : ∀ i, i < k → T'.pl.xiN i s ≠ 0 ∧ T'.pl.phiAng i s ∈ Ioo 0 Real.pi ∧
      T'.pl.phiAng k s ≤ T'.pl.phiAng i s ∧
      T'.pl.phiAng i s - T'.pl.phiAng k s ≤ Real.pi / 2 ∧ 0 ≤ T'.pl.Omega i s)
    (hτ : |T'.pl.tauTilt k s| < Real.pi / 2) (hx0 : T'.pl.xiN k s ≠ 0) (hΘneg : T'.pl.Theta k s < 0)
    (hNk : 0 < T'.pl.N k)
    (hAhalf : 1 / 2 ≤ T'.pl.Agrad k s) (hΩk : |T'.pl.Omega k s| ≤ 3.3 * T'.pl.sigmaFlat k)
    (hσk0 : 0 < T'.pl.sigmaFlat k)
    (hδM0 : 0 ≤ δM) :
    ∃ rA, HasDerivAt (fun x ↦ Real.log (T'.pl.Agrad k x)) rA s ∧
      |rA| ≤ Real.exp 1e-7 * (‖T'.pl.Glt k s‖ * |T'.pl.Omega k s| / T'.pl.Agrad k s +
          (∑ i ∈ Finset.range k, T'.pl.Omega i s * Real.sin (T'.pl.phiAng i s - T'.pl.phiAng k s)) +
          1.84 * TowerEstimates.epsUpTo eps k * T'.pl.sigmaFlat (k - 1)) + (δM +
            6.7 * δM * T'.pl.sigmaFlat k) := by
  have hnhds : Icc a b' ∈ 𝓝 s := Icc_mem_nhds hab.1 hab.2
  have hxi : T'.pl.xi k s ≠ 0 := smul_ne_zero hNk.ne' hx0
  have hΘ0 : T'.pl.Theta k s ≠ 0 := hΘneg.ne
  have hφk : T'.pl.phiAng k s ∈ Ioo 0 Real.pi := by
    have h := (TowerEstimates.lab_angle_of_tilt (T'.pl.xiN k s) hx0 hτ).1
    have hlt := abs_lt.1 hτ
    rw [show T'.pl.phiAng k s = T'.pl.tauTilt k s + Real.pi / 2 from h]; constructor <;> linarith
  have hX := manR_eps_s_pot_0_aux_feed (T'.pl.xi k s) ((T'.nbg k s).G s) (T'.pl.Glt k s)
      (T'.pl.Theta k s) (T'.pl.Omega k s)
    (T'.conjFactor k s) δM hxi hΘ0 hcpos.le hGk
  obtain ⟨rA, hrA, hb⟩ := manR_eps_s_pot_0_aux_rateA0 T' k eps ((T'.nbg k s).D s) hnhds htrk hEk
    hΘd.hasDerivWithinAt hΘ0 hX hNk hx0 hjets (fun i hi ↦ (hlad i hi).1)
      (fun i hi ↦ (hlad i hi).2) hφk
    (fun i hi ↦ ⟨(hfan_s i hi).1, (hfan_s i hi).2.1, (hfan_s i hi).2.2.1, (hfan_s i hi).2.2.2.1⟩)
      (fun i hi ↦ (hfan_s i hi).2.2.2.2)
  refine ⟨rA, hrA, hb.trans ?_⟩
  have hA : T'.pl.Agrad k s = |T'.pl.Theta k s| * ‖T'.pl.xi k s‖ := rfl
  have hexp7' : 1 ≤ Real.exp 1e-7 := Real.one_le_exp (by norm_num)
  have hconj1 : T'.conjFactor k s ≤ Real.exp 1e-7 := by
    have := abs_le.1 hconjk; linarith [this.2, Real.add_one_le_exp (1e-7 : ℝ)]
  have hG0 : 0 ≤ ‖T'.pl.Glt k s‖ * |T'.pl.Omega k s| / T'.pl.Agrad k s := by positivity
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range k,
      T'.pl.Omega i s * Real.sin (T'.pl.phiAng i s - T'.pl.phiAng k s) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    obtain ⟨-, -, h3, h4, h5⟩ := hfan_s i (Finset.mem_range.1 hi)
    exact mul_nonneg h5 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_pos]))
  have hfeed1 : T'.conjFactor k s *
      ((‖T'.pl.Glt k s‖ + δM) * |T'.pl.Omega k s| / (|T'.pl.Theta k s| * ‖T'.pl.xi k s‖)) ≤
      Real.exp 1e-7 * (‖T'.pl.Glt k s‖ * |T'.pl.Omega k s| / T'.pl.Agrad k s) +
        6.7 * δM * T'.pl.sigmaFlat k := by
    rw [← hA]
    have hsplit : (‖T'.pl.Glt k s‖ + δM) * |T'.pl.Omega k s| / T'.pl.Agrad k s =
        ‖T'.pl.Glt k s‖ * |T'.pl.Omega k s| / T'.pl.Agrad k s + δM * |T'.pl.Omega k s| /
          T'.pl.Agrad k s := by ring
    rw [hsplit, mul_add]
    have h1 : T'.conjFactor k s * (‖T'.pl.Glt k s‖ * |T'.pl.Omega k s| / T'.pl.Agrad k s) ≤
        Real.exp 1e-7 * (‖T'.pl.Glt k s‖ * |T'.pl.Omega k s| / T'.pl.Agrad k s) :=
          mul_le_mul_of_nonneg_right hconj1 hG0
    have h2 : δM * |T'.pl.Omega k s| / T'.pl.Agrad k s ≤
        δM * (3.3 * T'.pl.sigmaFlat k) / (1 / 2) := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hΩk hδM0) (by norm_num) hAhalf
    have h3 : T'.conjFactor k s * (δM * |T'.pl.Omega k s| / T'.pl.Agrad k s) ≤
        Real.exp 1e-7 * (δM * (3.3 * T'.pl.sigmaFlat k) / (1 / 2)) :=
      mul_le_mul hconj1 h2 (by positivity) (by positivity)
    have hexp7 : Real.exp 1e-7 ≤ 1 + 2e-7 := by cega
    have h4 : Real.exp 1e-7 * (δM * (3.3 * T'.pl.sigmaFlat k) / (1 / 2)) ≤
        6.7 * δM * T'.pl.sigmaFlat k := by
      have : 0 ≤ δM * T'.pl.sigmaFlat k := mul_nonneg hδM0 hσk0.le
      nlinarith
    linarith
  have hσkm1 : 0 ≤ T'.pl.sigmaFlat (k - 1) := Real.sqrt_nonneg _
  have hups0 : 0 ≤ TowerEstimates.epsUpTo eps k :=
    Finset.sum_nonneg fun i hi ↦ div_nonneg ((hlad i (Finset.mem_range.1 hi)).1) (by norm_num)
  have h184 : 0 ≤ 1.84 * TowerEstimates.epsUpTo eps k * T'.pl.sigmaFlat (k - 1) := by positivity
  nlinarith [hfeed1, hsum0, hexp7', mul_nonneg hδM0 hσk0.le, mul_nonneg (sub_nonneg.2 hexp7') h184,
      mul_nonneg (sub_nonneg.2 hexp7') hsum0]

set_option maxHeartbeats 800000 in
-- 219426 heartbeats: 3 `simp`, 1 `nlinarith`, 2 `positivity`; 74-line proof, 13-line statement
/-- Estimate of the rate of the normalised frequency `khat`: the strain term divided by `Df ‖w‖²` is
at most `exp (10⁻⁷) (aK (1 + 7 nK / ψ0) + Sabs + Sε) + (7 / ψ0 + 2) δM`. -/
private theorem manR_eps_s_pot_8_aux_rateK_est (ξ w : R2) (hw : w ≠ 0) (Df : ℝ) (hDpos : 0 < Df)
    (A₀ A₁ Gu Esep Ek E Er CM : R2 →L[ℝ] R2) (cΩ S aK nK Sabs Sε δM ψ0 : ℝ) (hψ0 : 0 < ψ0)
    (hsplit : A₁ - A₀ = Gu + Esep) (hA0dec : A₀ = CM + Er + Ek)
    (hGdec : Gu = E + cΩ • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec w))
      (perp (Tower.unitVec w)))
    (hCM22 : inner ℝ (perp (Tower.unitVec w)) (CM (perp (Tower.unitVec w))) = S)
    (hS : |S| ≤ Real.exp 1e-7 * Sabs)
    (hEn : ‖E‖ ≤ aK) (hEsepn : ‖Esep‖ ≤ δM) (hEkn : ‖Ek‖ ≤ δM) (hErn : ‖Er‖ ≤ Sε)
    (hcr : |inner ℝ (Tower.unitVec w) (Gu (perp (Tower.unitVec w)))| ≤ aK * nK) (hnK : 0 ≤ nK)
    (hc7 : |inner ℝ ξ w / Df| ≤ 7 / ψ0) :
    |(inner ℝ ξ w * inner ℝ w ((A₁ - A₀) (perp w)) - Df * inner ℝ (perp w) ((A₁ - A₀) (perp w))
        - Df * inner ℝ (perp w) (A₀ (perp w))) / (Df * ‖w‖ ^ 2)| ≤
      Real.exp 1e-7 * (aK * (1 + 7 * nK / ψ0) + (Sabs + Sε)) + (7 / ψ0 + 2) * δM := by
  obtain ⟨-, hû1, hûû, hpp1, hûp, hpû, hp1⟩ := Tower.reduced_dressed_prefix_aux_eps23_frame w hw
  set û : R2 := Tower.unitVec w with hû_def
  obtain ⟨-, -, hs3, -⟩ := Tower.reduced_dressed_prefix_aux_eps23_scale (A₁ - A₀) w hw
  obtain ⟨-, hs2, -, -⟩ := Tower.reduced_dressed_prefix_aux_eps23_scale (A₁ - A₀) w hw
  obtain ⟨-, ha2, -, -⟩ := Tower.reduced_dressed_prefix_aux_eps23_scale A₀ w hw
  set P' : R2 →L[ℝ] R2 := ContinuousLinearMap.smulRight (innerSL ℝ û) (perp û) with hP'
  have hP'a : ∀ x, P' x = inner ℝ û x • perp û := Tower.reduced_dressed_prefix_aux_eps23_P û
  have hG12 : inner ℝ û ((Gu + Esep) (perp û)) = inner ℝ û (E (perp û)) +
      inner ℝ û (Esep (perp û)) := by
    rw [add_apply, inner_add_right, hGdec]
    simp only [add_apply, smul_apply, hP'a, inner_add_right,
      hûp, zero_smul, smul_zero, inner_zero_right]
    ring
  have hG12' : inner ℝ û (Gu (perp û)) = inner ℝ û (E (perp û)) := by
    rw [hGdec]
    simp only [add_apply, smul_apply, hP'a, inner_add_right,
      hûp, zero_smul, smul_zero, inner_zero_right]
    ring
  have hG22 : inner ℝ (perp û) ((Gu + Esep) (perp û)) = inner ℝ (perp û) (E (perp û)) +
      inner ℝ (perp û) (Esep (perp û)) := by
    rw [add_apply, inner_add_right, hGdec]
    simp only [add_apply, smul_apply, hP'a, inner_add_right,
      hûp, zero_smul, smul_zero, inner_zero_right]
    ring
  have ha22 : inner ℝ (perp û) (A₀ (perp û)) = S + inner ℝ (perp û) (Er (perp û)) +
      inner ℝ (perp û) (Ek (perp û)) := by
    rw [hA0dec, add_apply, add_apply, inner_add_right, inner_add_right, hCM22]
  have hent : ∀ (M : R2 →L[ℝ] R2) (x y : R2), ‖x‖ = 1 → ‖y‖ = 1 → |inner ℝ x (M y)| ≤ ‖M‖ :=
    fun M x y hx hy ↦ Tower.reduced_dressed_prefix_aux_eps23_entry M x y hx hy
  have e2 := hent E (perp û) (perp û) hp1 hp1
  have e4 := hent Er (perp û) (perp û) hp1 hp1
  have e6 := hent Esep û (perp û) hû1 hp1
  have e7 := hent Esep (perp û) (perp û) hp1 hp1
  have e8 := hent Ek (perp û) (perp û) hp1 hp1
  have hrDform : (inner ℝ ξ w * inner ℝ w ((A₁ - A₀) (perp w)) -
      Df * inner ℝ (perp w) ((A₁ - A₀) (perp w))
        - Df * inner ℝ (perp w) (A₀ (perp w))) / (Df * ‖w‖ ^ 2) =
      (inner ℝ ξ w / Df) * inner ℝ û ((Gu + Esep) (perp û)) -
        inner ℝ (perp û) ((Gu + Esep) (perp û))
        - inner ℝ (perp û) (A₀ (perp û)) := by
    rw [hs3, hs2, ha2, hsplit]
    field_simp
    ring
  rw [hrDform, hG12, hG22, ha22]
  rw [hG12'] at hcr
  have hq0 : 0 ≤ 7 / ψ0 := by positivity
  have ha0 : 0 ≤ aK := (norm_nonneg _).trans hEn
  have hSε0 : 0 ≤ Sε := (norm_nonneg _).trans hErn
  have t1 : |inner ℝ ξ w / Df * (inner ℝ û (E (perp û)) + inner ℝ û (Esep (perp û)))| ≤
      7 / ψ0 * (aK * nK + δM) := by
    rw [abs_mul]
    exact mul_le_mul hc7 ((abs_add_le _ _).trans (add_le_add hcr (e6.trans hEsepn)))
        (abs_nonneg _) hq0
  have t2 : |inner ℝ (perp û) (E (perp û)) + inner ℝ (perp û) (Esep (perp û))| ≤ aK + δM :=
    (abs_add_le _ _).trans (add_le_add (e2.trans hEn) (e7.trans hEsepn))
  have t5 := abs_sub (inner ℝ ξ w / Df * (inner ℝ û (E (perp û)) + inner ℝ û (Esep (perp û)))
      - (inner ℝ (perp û) (E (perp û)) + inner ℝ (perp û) (Esep (perp û))))
    (S + inner ℝ (perp û) (Er (perp û)) + inner ℝ (perp û) (Ek (perp û)))
  have t6 := abs_sub (inner ℝ ξ w / Df * (inner ℝ û (E (perp û)) + inner ℝ û (Esep (perp û))))
    (inner ℝ (perp û) (E (perp û)) + inner ℝ (perp û) (Esep (perp û)))
  have t7 := abs_add_le (S + inner ℝ (perp û) (Er (perp û))) (inner ℝ (perp û) (Ek (perp û)))
  have t7' := abs_add_le S (inner ℝ (perp û) (Er (perp û)))
  have hL : |inner ℝ ξ w / Df * (inner ℝ û (E (perp û)) + inner ℝ û (Esep (perp û)))
        - (inner ℝ (perp û) (E (perp û)) + inner ℝ (perp û) (Esep (perp û)))
        - (S + inner ℝ (perp û) (Er (perp û)) + inner ℝ (perp û) (Ek (perp û)))| ≤
      7 / ψ0 * (aK * nK + δM) + (aK + δM) + (Real.exp 1e-7 * Sabs + Sε + δM) := by linarith
  refine hL.trans ?_
  have hbr : 7 / ψ0 * (aK * nK + δM) + (aK + δM) + (Real.exp 1e-7 * Sabs + Sε + δM) =
      aK * (1 + 7 * nK / ψ0) + Real.exp 1e-7 * Sabs + Sε + (7 / ψ0 + 2) * δM := by ring
  rw [hbr]
  have hexp1 : (1 : ℝ) ≤ Real.exp 1e-7 := Real.one_le_exp (by norm_num)
  have h1 : 0 ≤ aK * (1 + 7 * nK / ψ0) := by positivity
  nlinarith [h1, hSε0, hexp1, hq0]

/-- Pointwise rate of `log khat k` during the manoeuvre, bounded by the shears of the older layers
times their angle terms, their jet errors, and `(7 / psi0 (k + 1) + 2) δM`. -/
private theorem manR_eps_s_pot_8_aux_rateK
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (δE δM : ℝ)
    (hδM : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ δM ∧
      δM ≤ δE ∧ δM ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k ∧ δM ≤ 1e-12 * T'.pl.psi0 (k + 1))
    (hEsep : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δM)
    (hEk : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δM)
    (hhessΓ : ∀ m', m' = k ∨ m' = k + 1 → ∀ u ∈ Ioc (T.pl.t k) ts,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m' u),
      DifferentiableAt ℝ (T'.GamFlat m' u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m' u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m' u)) x‖ ≤ T'.gaugeL Cn m')
    (hκC : ∀ u ∈ Icc (T.pl.t k) ts, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6 ∧
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6)
    (hcross : ∀ s ∈ Ioc (T.pl.t k) ts, T'.pl.LeverCross (T'.epsJRing Cε) k s)
    (hthrConj : 8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11)
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hlevU : ∀ u ∈ Icc (T.pl.t k) U, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) :
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 0 < T'.pl.khat k u) ∧
    ContinuousOn (fun x ↦ Real.log (T'.pl.khat k x)) (Icc (T'.pl.manStart (k + 1)) U) ∧
    ∀ s ∈ Ioo (T'.pl.manStart (k + 1)) U, ∃ rD : ℝ,
          HasDerivAt (fun x ↦ Real.log (T'.pl.khat k x)) rD s ∧
      |rD| ≤ Real.exp 1e-7 *
          (T'.epsJRing Cε k * T'.pl.sigmaFlat k *
            (1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1)) +
            ∑ i ∈ Finset.range k, (|T'.pl.Omega i s| *
                |inner ℝ (Tower.unitVec (T'.pl.xi i s)) (Tower.unitVec (T'.pl.xi k s)) *
                  inner ℝ (Tower.unitVec (T'.pl.xi i s)) (perp (Tower.unitVec (T'.pl.xi k s)))| +
              T'.epsJRing Cε i * T'.pl.sigmaFlat i)) +
        (7 / T'.pl.psi0 (k + 1) + 2) * δM := by
  obtain ⟨hAg, -, -, -, hkms, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id hrun
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have htk' : T'.pl.t k = T.pl.t k := (hAg.pl.times k le_rfl).1
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hink : T'.pl.tIn k ≤ T.pl.t k := by
    change T'.pl.t (k - 1) ≤ T.pl.t k
    rw [(hAg.pl.times (k - 1) (by omega)).1]; exact hmonoT (k - 1) k (by omega) le_rfl
  have hinc : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel, htk']
  have hUts : U ≤ ts := hU.2
  have hUt1 : U ≤ t₁ := hUts.trans hts.2
  have htkU : T.pl.t k < U := hkms.trans_le hU.1
  have hltk : T'.pl.tIn k < t₁ := lt_of_le_of_lt hink (htkU.trans_le hUt1)
  have hltc : T'.pl.tIn (k + 1) < t₁ := by rw [hinc]; exact htkU.trans_le hUt1
  have hψ₀ : 0 < T'.pl.psi0 (k + 1) :=
    (manR_laws K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁ hrun
      hB' hreg ts hts htk hrec
      hcar hgrow hms hexc δE δM hδM hhessΓ hκC hthrConj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNk : 0 < T'.pl.N k := by
    have : T'.pl.N k = (T'.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
    rw [this]; exact Real.exp_pos _
  have htrk := chainR_drive_window_aux_xi (K := K) (hK := hK) (χ₀ := χ₀) (hχ := hχ) (η := η)
      (b := b) (T := T) (k := k)
    (βnext := βnext) (Λnext := Λnext) (aPrevNext := aPrevNext) (c := c) (T' := T') (t₁ := t₁)
      (hrun := hrun) (hreg := hreg)
    (j := k) (hj1 := hk) (hjk := by omega) (hlt := hltk)
  have htrc := chainR_drive_window_aux_xi (K := K) (hK := hK) (χ₀ := χ₀) (hχ := hχ) (η := η)
      (b := b) (T := T) (k := k)
    (βnext := βnext) (Λnext := Λnext) (aPrevNext := aPrevNext) (c := c) (T' := T') (t₁ := t₁)
      (hrun := hrun) (hreg := hreg)
    (j := k + 1) (hj1 := by omega) (hjk := le_rfl) (hlt := hltc)
  set ξf : ℝ → R2 := T'.pl.xiN (k + 1)
  set wf : ℝ → R2 := T'.pl.xiN k
  set Df : ℝ → ℝ := fun s ↦ inner ℝ (perp (ξf s)) (wf s)
  set Dn : ℝ → ℝ := fun s ↦ inner ℝ (perp (ξf s)) ((‖wf s‖)⁻¹ • wf s)
  have hkhat : ∀ s, T'.pl.khat k s = Dn s := fun s ↦ rfl
  have hD0 : ∀ s ∈ Icc (T.pl.t k) U, 0 < Df s := fun s hs ↦ hlevU s hs
  have hw0 : ∀ s ∈ Icc (T.pl.t k) U, wf s ≠ 0 := by
    intro s hs h0
    have h := hD0 s hs
    rw [show Df s = inner ℝ (perp (ξf s)) (wf s) from rfl, h0, inner_zero_right] at h
    exact lt_irrefl _ h
  have hDnD : ∀ s ∈ Icc (T.pl.t k) U, Dn s = Df s / ‖wf s‖ := fun s _ ↦ by
    change inner ℝ (perp (ξf s)) ((‖wf s‖)⁻¹ • wf s) = inner ℝ (perp (ξf s)) (wf s) / ‖wf s‖
    rw [inner_smul_right, div_eq_inv_mul]
  have hDn0 : ∀ s ∈ Icc (T.pl.t k) U, 0 < Dn s := fun s hs ↦ by
    rw [hDnD s hs]; exact div_pos (hD0 s hs) (norm_pos_iff.2 (hw0 s hs))
  have hûeq : ∀ s, Tower.unitVec (T'.pl.xi k s) = Tower.unitVec (wf s) := fun s ↦
    TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _ hNk _
  have hxis : ∀ s, (‖T'.pl.xi k s‖)⁻¹ • T'.pl.xi k s = Tower.unitVec (wf s) := fun s ↦ by
    rw [← hûeq s]; unfold Tower.unitVec; rw [one_div]
  have hIccU : Icc (T'.pl.manStart (k + 1)) U ⊆ Icc (T.pl.t k) U := Icc_subset_Icc hkms.le le_rfl
  have hpos : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 0 < T'.pl.khat k u := fun u hu ↦ by
    rw [hkhat]; exact hDn0 u (hIccU hu)
  have hξC : ContinuousOn ξf (Icc (T.pl.t k) U) := fun u hu ↦
    ((htrc u ⟨by rw [hinc]; exact hu.1, hu.2.trans hUt1⟩).continuousWithinAt).mono
      (Icc_subset_Icc (by rw [hinc]) hUt1)
  have hwC : ContinuousOn wf (Icc (T.pl.t k) U) := fun u hu ↦
    ((htrk u ⟨hink.trans hu.1, hu.2.trans hUt1⟩).continuousWithinAt).mono (Icc_subset_Icc hink hUt1)
  have hperpC : Continuous (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    have h1 : Continuous (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
    have h0 : Continuous (fun v : R2 ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous
    exact (h1.neg.smul continuous_const).add (h0.smul continuous_const)
  have hDnC : ContinuousOn Dn (Icc (T.pl.t k) U) :=
    ((hperpC.comp_continuousOn hξC).inner
      (((hwC.norm).inv₀ fun s hs ↦ norm_ne_zero_iff.2 (hw0 s hs)).smul hwC))
  have hlogC : ContinuousOn (fun x ↦ Real.log (T'.pl.khat k x))
      (Icc (T'.pl.manStart (k + 1)) U) := by
    refine ContinuousOn.log (hDnC.mono hIccU) fun u hu ↦ ?_
    exact (hDn0 u (hIccU hu)).ne'
  refine ⟨hpos, hlogC, ?_⟩
  intro s hs
  have hsk : s ∈ Ioo (T.pl.t k) U := ⟨hkms.trans hs.1, hs.2⟩
  have hskI : s ∈ Icc (T.pl.t k) U := ⟨hsk.1.le, hsk.2.le⟩
  have hsT : s ∈ Icc (T.pl.t k) ts := ⟨hsk.1.le, hsk.2.le.trans hUts⟩
  have hsIoc : s ∈ Ioc (T.pl.t k) ts := ⟨hsk.1, hsk.2.le.trans hUts⟩
  have hsera : s ∈ Icc (T'.pl.tIn k) t₁ := ⟨hink.trans hsk.1.le, hsk.2.le.trans hUt1⟩
  have hserac : s ∈ Icc (T'.pl.tIn (k + 1)) t₁ :=
    ⟨by rw [hinc]; exact hsk.1.le, hsk.2.le.trans hUt1⟩
  have hnhds : Icc (T'.pl.tIn k) t₁ ∈ nhds s :=
    Icc_mem_nhds (lt_of_le_of_lt hink hsk.1) (hsk.2.trans_le hUt1)
  have hnhdsc : Icc (T'.pl.tIn (k + 1)) t₁ ∈ nhds s := by
    rw [hinc]; exact Icc_mem_nhds hsk.1 (hsk.2.trans_le hUt1)
  obtain ⟨-, -, hjets⟩ := hrec s hsT
  have hJk : SiteJetBoundsRing T' (T'.epsJRing Cε) k s := hjets k le_rfl
  have hcap : |T'.pl.childC k s| ≤ 7 := hcapU s ⟨hs.1.le, hs.2.le⟩
  have hDk : (T'.nbg k t₁).D s = (T'.nbg k s).D s :=
    chainR_drive_window_aux_nbgD T' k t₁ s hsera.1 hsera.2
  have hDc : (T'.nbg (k + 1) t₁).D s = (T'.nbg (k + 1) s).D s :=
    chainR_drive_window_aux_nbgD T' (k + 1) t₁ s hserac.1 hserac.2
  set A₀ : R2 →L[ℝ] R2 := (T'.nbg k s).D s
  set A₁ : R2 →L[ℝ] R2 := (T'.nbg (k + 1) s).D s
  have hξ' : HasDerivAt ξf (-(ContinuousLinearMap.adjoint A₁ (ξf s))) s := by
    have h := (htrc s hserac).hasDerivAt hnhdsc; rwa [hDc] at h
  have hw' : HasDerivAt wf (-(ContinuousLinearMap.adjoint A₀ (wf s))) s := by
    have h := (htrk s hsera).hasDerivAt hnhds; rwa [hDk] at h
  have hperp : HasDerivAt (fun x ↦ perp (ξf x))
      (perp (-(ContinuousLinearMap.adjoint A₁ (ξf s)))) s :=
    hasDerivWithinAt_univ.1 (Tower.frame2D_facts_aux_perp_hasDerivWithinAt hξ'.hasDerivWithinAt)
  have hDd := hperp.inner ℝ hw'
  have hwu : wf s ≠ 0 := hw0 s hskI
  have hnsq := hw'.norm_sq
  have hDpos := hD0 s hskI
  have hnpos : 0 < ‖wf s‖ := norm_pos_iff.2 hwu
  have hlogD := hDd.log hDpos.ne'
  have hlogn := (hnsq.log (pow_ne_zero 2 hnpos.ne')).const_mul (1 / 2 : ℝ)
  have hev : (fun x ↦ Real.log (T'.pl.khat k x)) =ᶠ[nhds s] fun x ↦
      Real.log (Df x) - (1 / 2 : ℝ) * Real.log (‖wf x‖ ^ 2) := by
    filter_upwards [Icc_mem_nhds hsk.1 hsk.2] with x hx
    rw [hkhat, hDnD x hx, Real.log_div (hD0 x hx).ne' (norm_ne_zero_iff.2 (hw0 x hx)), Real.log_pow]
    push_cast; ring
  have hlnDn : HasDerivAt (fun x ↦ Real.log (T'.pl.khat k x))
      ((inner ℝ (perp (ξf s)) (-(ContinuousLinearMap.adjoint A₀ (wf s))) +
        inner ℝ (perp (-(ContinuousLinearMap.adjoint A₁ (ξf s)))) (wf s)) / Df s -
       (1 / 2 : ℝ) *
         ((2 * inner ℝ (wf s) (-(ContinuousLinearMap.adjoint A₀ (wf s)))) / ‖wf s‖ ^ 2)) s :=
    (hlogD.sub hlogn).congr_of_eventuallyEq hev
  have hpn : ∀ v : R2, perp (-v) = -perp v := fun v ↦ by
    rw [show -v = (-1 : ℝ) • v by simp, Tower.frame2D_facts_aux_perp_smul]; simp
  have e3' : inner ℝ (perp (ξf s)) (-(ContinuousLinearMap.adjoint A₀ (wf s))) =
      -inner ℝ (A₀ (perp (ξf s))) (wf s) := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  have e4' : inner ℝ (perp (-(ContinuousLinearMap.adjoint A₁ (ξf s)))) (wf s) =
      inner ℝ (ξf s) (A₁ (perp (wf s))) := by
    rw [hpn, inner_neg_left, Layer.inner_perp_left, neg_neg,
        ContinuousLinearMap.adjoint_inner_left]
  have e5' : inner ℝ (wf s) (-(ContinuousLinearMap.adjoint A₀ (wf s))) =
      -inner ℝ (A₀ (wf s)) (wf s) := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  have hrDval : (inner ℝ (perp (ξf s)) (-(ContinuousLinearMap.adjoint A₀ (wf s))) +
        inner ℝ (perp (-(ContinuousLinearMap.adjoint A₁ (ξf s)))) (wf s)) / Df s -
       (1 / 2 : ℝ) *
         ((2 * inner ℝ (wf s) (-(ContinuousLinearMap.adjoint A₀ (wf s)))) / ‖wf s‖ ^ 2) =
      (inner ℝ (ξf s) (wf s) * inner ℝ (wf s) ((A₁ - A₀) (perp (wf s)))
        - Df s * inner ℝ (perp (wf s)) ((A₁ - A₀) (perp (wf s)))
        - Df s * inner ℝ (perp (wf s)) (A₀ (perp (wf s)))) / (Df s * ‖wf s‖ ^ 2) := by
    rw [e3', e4', e5']
    have h := Tower.reduced_dressed_prefix_aux_eps23_alg (ξf s) (wf s) A₀ A₁ hDpos.ne'
    rw [← h]
    rw [show inner ℝ (perp (ξf s)) (wf s) = Df s from rfl]
    field_simp
    ring
  obtain ⟨-, hû1, -, -, -, hpû, hp1⟩ := Tower.reduced_dressed_prefix_aux_eps23_frame (wf s) hwu
  set û : R2 := Tower.unitVec (wf s)
  set Gu : R2 →L[ℝ] R2 := fderiv ℝ (T'.pl.uL k s) 0
  set Esep : R2 →L[ℝ] R2 := A₁ - A₀ - Gu with hEsep_def
  have hEsepn : ‖Esep‖ ≤ δM := hEsep s hsIoc
  have hsplit : A₁ - A₀ = Gu + Esep := by rw [hEsep_def]; abel
  set Ek : R2 →L[ℝ] R2 := A₀ - T'.pl.Dlt k s with hEk_def
  have hEkn : ‖Ek‖ ≤ δM := hEk s hsIoc
  set E : R2 →L[ℝ] R2 := Gu - (T'.conjFactor k s * T'.pl.Omega k s) •
    ContinuousLinearMap.smulRight (innerSL ℝ û) (perp û) with hE
  have hEn : ‖E‖ ≤ T'.epsJRing Cε k * T'.pl.sigmaFlat k := by
    have h := hJk.vel; rw [hxis] at h; exact h
  have hGdec : Gu = E + (T'.conjFactor k s * T'.pl.Omega k s) • ContinuousLinearMap.smulRight
      (innerSL ℝ û) (perp û) := by
    cas
  have hcr : |inner ℝ û (Gu (perp û))| ≤ T'.epsJRing Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^
      (-(1 / 2 : ℝ)) := by
    have h := hcross s hsIoc
    unfold Tower.TowerData.LeverCross at h
    rw [hxis] at h
    exact h
  have hjets' : ∀ i < k, SiteJetBoundsRing T' (T'.epsJRing Cε) i s := fun i hi ↦ hjets i hi.le
  have hErn := chainR_drive_window_aux_site T' (T'.epsJRing Cε) k s hjets'
  set CM : R2 →L[ℝ] R2 := Tower.classMGradient (deriv T'.pl.ψ s) (fun i' ↦
      T'.conjFactor i' s * T'.pl.Omega i' s)
    (fun i' ↦ Tower.unitVec (T'.pl.xi i' s)) k with hCM
  set Er : R2 →L[ℝ] R2 := T'.pl.Dlt k s - CM with hEr_def
  have hA0dec : A₀ = CM + Er + Ek := by rw [hEr_def, hEk_def]; abel
  have hJop : ∀ x : R2, Tower.Jop x = perp x := TowerEstimates.classM_rates_J_aux
  have hsw2 : ∀ y : R2, inner ℝ (perp û) (perp y) = inner ℝ y û := fun y ↦ by
    rw [Tower.reduced_dressed_prefix_aux_eps23_pp, real_inner_comm]
  have hCMa : ∀ x y : R2, inner ℝ x (CM y) = deriv T'.pl.ψ s * inner ℝ x (perp y) +
      ∑ i ∈ Finset.range k, (T'.conjFactor i s * T'.pl.Omega i s) *
        (inner ℝ (Tower.unitVec (T'.pl.xi i s)) y *
          inner ℝ x (perp (Tower.unitVec (T'.pl.xi i s)))) := by
    intro x y
    simp only [hCM, Tower.classMGradient, add_apply, smul_apply,
      sum_apply, Tower.reduced_dressed_prefix_aux_eps23_P, hJop, inner_add_right,
        inner_smul_right, inner_sum]
  have hCM22 : inner ℝ (perp û) (CM (perp û)) =
      ∑ i ∈ Finset.range k, (T'.conjFactor i s * T'.pl.Omega i s) *
          (inner ℝ (Tower.unitVec (T'.pl.xi i s)) (perp û) *
            inner ℝ (Tower.unitVec (T'.pl.xi i s)) û) := by
    rw [hCMa, Layer.perp_perp]
    simp only [inner_neg_right, hpû, neg_zero, mul_zero, zero_add, hsw2]
  have hcΩ : ∀ i ∈ Finset.range k, |T'.conjFactor i s * T'.pl.Omega i s| ≤
      Real.exp 1e-7 * |T'.pl.Omega i s| := by
    intro i hi
    have hc := (hjets i (Finset.mem_range.1 hi).le).conj
    have hcpos : 0 < T'.conjFactor i s := lt_of_lt_of_le (Real.exp_pos _) hc.1
    rw [abs_mul, abs_of_pos hcpos]
    exact mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _)
  have hS : |∑ i ∈ Finset.range k, (T'.conjFactor i s * T'.pl.Omega i s) *
        (inner ℝ (Tower.unitVec (T'.pl.xi i s)) (perp û) *
          inner ℝ (Tower.unitVec (T'.pl.xi i s)) û)| ≤
      Real.exp 1e-7 * ∑ i ∈ Finset.range k,
        |T'.pl.Omega i s| * |inner ℝ (Tower.unitVec (T'.pl.xi i s)) û *
        inner ℝ (Tower.unitVec (T'.pl.xi i s)) (perp û)| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, mul_comm (inner ℝ (Tower.unitVec (T'.pl.xi i s)) (perp û)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcΩ i hi) (abs_nonneg _)
  have hCu : T'.pl.childC k s = T'.pl.psi0 (k + 1) * (inner ℝ (ξf s) (wf s) / Df s) := by
    have hr : (‖wf s‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hwu)
    change T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) s)
        ((‖T'.pl.xiN k s‖)⁻¹ • T'.pl.xiN k s) /
        inner ℝ (perp (T'.pl.xiN (k + 1) s)) ((‖T'.pl.xiN k s‖)⁻¹ • T'.pl.xiN k s) = _
    rw [inner_smul_right, inner_smul_right, mul_div_assoc, mul_div_mul_left _ _ hr]
  have hc7 : |inner ℝ (ξf s) (wf s) / Df s| ≤ 7 / T'.pl.psi0 (k + 1) := by
    rw [le_div_iff₀ hψ₀, ← abs_of_pos hψ₀, ← abs_mul, mul_comm, ← hCu]; exact hcap
  refine ⟨_, hlnDn, ?_⟩
  rw [hrDval]
  have hest := manR_eps_s_pot_8_aux_rateK_est (ξf s) (wf s) hwu (Df s) hDpos A₀ A₁ Gu
      Esep Ek E Er CM
    (T'.conjFactor k s * T'.pl.Omega k s) _ (T'.epsJRing Cε k * T'.pl.sigmaFlat k)
      (T'.pl.N k ^ (-(1 / 2 : ℝ))) _
    (∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i) δM (T'.pl.psi0 (k + 1)) hψ₀
    hsplit hA0dec hGdec hCM22 hS hEn hEsepn hEkn hErn hcr (Real.rpow_nonneg hNk.le _) hc7
  rw [hûeq, Finset.sum_add_distrib]
  exact hest

/-- Closed form of the second dressing error: `1 + e2` is the child conjugation factor times the
amplitude ratio `Agrad k u / Agrad k (manStart)` times the frequency ratio
`khat (manStart) / khat u` times `1 - r`. -/
private theorem manR_eps_s_lit3_6_aux_e2form {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) (u δM : ℝ)
    (eps : ℕ → ℝ) (hκ : 0 < κc) (hψ₀ : T'.pl.psi0 (k + 1) ≠ 0)
    (hξk : T'.pl.xiN k u ≠ 0) (hΘ : T'.pl.Theta k u < 0) (hNk : 0 < T'.pl.N k)
    (hkh : 0 < T'.pl.khat k u) (hkhm : 0 < T'.pl.khat k (T'.pl.manStart (k + 1)))
    (hAms : 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1))) (hA4 : 0 < T'.pl.Aflat4 (k + 1))
    (hjets : ∀ i ≤ k, SiteJetBoundsRing T' eps i u)
    (hG : ‖(T'.nbg (k + 1) u).G u - T'.pl.Glt (k + 1) u‖ ≤ δM) (hc : 0 < T'.conjFactor (k + 1) u) :
    T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
          ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) *
          T'.pl.khat k u / T'.pl.varpiS k - 1 + 1 =
      (T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) *
        (T'.pl.khat k u / T'.pl.khat k (T'.pl.manStart (k + 1))) ∧
    ∃ r : ℝ,
      |r| ≤ ‖T'.pl.xiN (k + 1) u‖ / T'.pl.khat k u *
          (((∑ i ∈ Finset.range k, (1 + eps i) * T'.pl.Agrad i u) +
            eps k * T'.pl.Agrad k u) / T'.pl.Agrad k u) +
        δM / (T'.pl.Agrad k u * T'.pl.khat k u) * ‖T'.pl.xiN (k + 1) u‖ ∧
      Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) u *
            (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
              (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
            feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k u) /
              (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k) - 1 + 1 =
        T'.conjFactor (k + 1) u * (T'.pl.Agrad k u / T'.pl.Agrad k (T'.pl.manStart (k + 1))) *
          (T'.pl.khat k (T'.pl.manStart (k + 1)) / T'.pl.khat k u) * (1 - r) := by
  set ξf : R2 := T'.pl.xiN (k + 1) u with hξf
  set w : R2 := T'.pl.xiN k u
  set ms : ℝ := T'.pl.manStart (k + 1)
  set Dn : ℝ := T'.pl.khat k u
  set Dm : ℝ := T'.pl.khat k ms
  set c : ℝ := T'.conjFactor (k + 1) u
  set s1 : ℝ := Real.sqrt (κc * T'.pl.Agrad k ms)
  set s2 : ℝ := Real.sqrt (κc * T'.pl.Aflat4 (k + 1))
  have hs1pos : 0 < s1 := Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hs2pos : 0 < s2 := Real.sqrt_pos.2 (mul_pos hκ hA4)
  have hs1sq : s1 ^ 2 = κc * T'.pl.Agrad k ms := Real.sq_sqrt (mul_pos hκ hAms).le
  have hs2sq : s2 ^ 2 = κc * T'.pl.Aflat4 (k + 1) := Real.sq_sqrt (mul_pos hκ hA4).le
  have hlam : T'.pl.levelScale k = s1 / (s2 * Dm) := rfl
  have hϖ : T'.pl.varpiS k = T'.pl.psi0 (k + 1) * s1 := rfl
  have hcne : c ≠ 0 := hc.ne'
  refine ⟨?_, ?_⟩
  · rw [hlam, hϖ]
    field_simp
    ring
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hξk
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hξk
  have hunit : ‖(‖w‖)⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  have hDnu : Dn ≠ 0 := hkh.ne'
  have hξ0 : ξf ≠ 0 := by
    intro h0; apply hDnu
    change inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) = 0
    rw [← hξf, h0]; simp [perp]
  have hξn0 : ‖ξf‖ ≠ 0 := norm_ne_zero_iff.2 hξ0
  have hxi : T'.pl.xi k u = T'.pl.N k • w := rfl
  have hAgrad : T'.pl.Agrad k u = -T'.pl.Theta k u * (T'.pl.N k * ‖w‖) := by
    unfold Tower.TowerData.Agrad
    rw [abs_of_neg hΘ, hxi, norm_smul, Real.norm_eq_abs, abs_of_pos hNk]
  have hAu : 0 < T'.pl.Agrad k u := by
    rw [hAgrad]; have := mul_pos hNk hwpos; nlinarith
  have hlever : inner ℝ (perp ξf) (T'.pl.Theta k u • T'.pl.xi k u) = -(T'.pl.Agrad k u * Dn) := by
    have hDn' : Dn = (‖w‖)⁻¹ * inner ℝ (perp ξf) w := by
      change inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) = _
      rw [inner_smul_right]
    rw [hxi, smul_smul, inner_smul_right, hAgrad, hDn']
    field_simp
  have hGM : TowerEstimates.TowerData.GM T'.pl (k + 1) u =
      (∑ i ∈ Finset.range k, T'.pl.Theta i u • T'.pl.xi i u) + T'.pl.Theta k u • T'.pl.xi k u := by
    simp only [TowerEstimates.TowerData.GM, TowerEstimates.TowerData.ThetaS, Finset.sum_range_succ]
  have hGerr :=
    (K13b_site_coefficients_perturbed_ring T' eps (k + 1) u (fun i hi ↦ hjets i (by omega))).2
  set rest : R2 := (T'.pl.Glt (k + 1) u - TowerEstimates.TowerData.GM T'.pl (k + 1) u) +
      ∑ i ∈ Finset.range k,
      T'.pl.Theta i u • T'.pl.xi i u
    with hrest
  have hGsplit : T'.pl.Glt (k + 1) u = rest + T'.pl.Theta k u • T'.pl.xi k u := by
    rw [hrest, hGM]; abel
  set dG : R2 := (T'.nbg (k + 1) u).G u - T'.pl.Glt (k + 1) u with hdG
  have hGn : (T'.nbg (k + 1) u).G u = rest + T'.pl.Theta k u • T'.pl.xi k u + dG := by
    rw [hdG, hGsplit]; abel
  have hneg : -(inner ℝ (perp ξf) ((T'.nbg (k + 1) u).G u)) =
      T'.pl.Agrad k u * Dn - (inner ℝ (perp ξf) rest + inner ℝ (perp ξf) dG) := by
    rw [hGn, inner_add_right, inner_add_right, hlever]; ring
  have hrest_n : ‖rest‖ ≤ (∑ i ∈ Finset.range k, (1 + eps i) * T'.pl.Agrad i u) +
      eps k * T'.pl.Agrad k u := by
    have h1 : ‖T'.pl.Glt (k + 1) u - TowerEstimates.TowerData.GM T'.pl (k + 1) u‖ ≤
        (∑ i ∈ Finset.range k, eps i * T'.pl.Agrad i u) + eps k * T'.pl.Agrad k u := by
      have := hGerr; rwa [Finset.sum_range_succ] at this
    have h2 : ‖∑ i ∈ Finset.range k, T'.pl.Theta i u • T'.pl.xi i u‖ ≤ ∑ i ∈ Finset.range k,
        T'.pl.Agrad i u := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
      rw [norm_smul, Real.norm_eq_abs]; rfl
    calc ‖rest‖ ≤ ‖T'.pl.Glt (k + 1) u - TowerEstimates.TowerData.GM T'.pl (k + 1) u‖ + ‖∑ i ∈
          Finset.range k,
          T'.pl.Theta i u • T'.pl.xi i u‖ :=
        norm_add_le _ _
      _ ≤ _ := by
        rw [show (∑ i ∈ Finset.range k, (1 + eps i) * T'.pl.Agrad i u) =
          (∑ i ∈ Finset.range k, T'.pl.Agrad i u) + ∑ i ∈ Finset.range k, eps i * T'.pl.Agrad i u by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
        linarith
  have hADpos : 0 < T'.pl.Agrad k u * Dn := mul_pos hAu hkh
  set r : ℝ := (inner ℝ (perp ξf) rest + inner ℝ (perp ξf) dG) / (T'.pl.Agrad k u * Dn) with hr
  refine ⟨r, ?_, ?_⟩
  · have hin1 : |inner ℝ (perp ξf) rest| ≤ ‖ξf‖ * ‖rest‖ := by
      calc _ ≤ ‖perp ξf‖ * ‖rest‖ := abs_real_inner_le_norm _ _
        _ = _ := by rw [Tower.frame2D_facts_aux_norm_perp]
    have hin2 : |inner ℝ (perp ξf) dG| ≤ ‖ξf‖ * δM := by
      calc _ ≤ ‖perp ξf‖ * ‖dG‖ := abs_real_inner_le_norm _ _
        _ = ‖ξf‖ * ‖dG‖ := by rw [Tower.frame2D_facts_aux_norm_perp]
        _ ≤ ‖ξf‖ * δM := mul_le_mul_of_nonneg_left hG (norm_nonneg _)
    rw [hr, abs_div, abs_of_pos hADpos, div_le_iff₀ hADpos]
    have hsplit :
        (‖ξf‖ / Dn * (((∑ i ∈ Finset.range k, (1 + eps i) * T'.pl.Agrad i u) +
          eps k * T'.pl.Agrad k u) / T'.pl.Agrad k u) +
          δM / (T'.pl.Agrad k u * Dn) * ‖ξf‖) * (T'.pl.Agrad k u * Dn) =
        ‖ξf‖ * ((∑ i ∈ Finset.range k, (1 + eps i) * T'.pl.Agrad i u) + eps k * T'.pl.Agrad k u) +
          ‖ξf‖ * δM := by
      grind
    rw [hsplit]
    have h1 : ‖ξf‖ * ‖rest‖ ≤
        ‖ξf‖ * ((∑ i ∈ Finset.range k, (1 + eps i) * T'.pl.Agrad i u) + eps k * T'.pl.Agrad k u) :=
      mul_le_mul_of_nonneg_left hrest_n (norm_nonneg _)
    exact (abs_add_le _ _).trans (by linarith)
  · have hchild : T'.pl.childC k u = T'.pl.psi0 (k + 1) * inner ℝ ξf ((‖w‖)⁻¹ • w) /
        inner ℝ (perp ξf) ((‖w‖)⁻¹ • w) := rfl
    have hfd : feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k u) =
        T'.pl.psi0 (k + 1) ^ 2 * ‖ξf‖ ^ 2 / Dn ^ 2 := by
      rw [hchild]
      exact BoussinesqBlowup.Tower.reduced_dressed_prefix_aux_eps23_feedDen (T'.pl.psi0 (k + 1)) ξf
          ((‖w‖)⁻¹ • w) hunit hDnu
    have hA1 : T'.pl.Agrad k ms = s1 ^ 2 / κc := by rw [hs1sq]; field_simp
    have hA2 : T'.pl.Aflat4 (k + 1) = s2 ^ 2 / κc := by rw [hs2sq]; field_simp
    have h1r : T'.pl.Agrad k u * Dn * (1 - r) = T'.pl.Agrad k u * Dn -
        (inner ℝ (perp ξf) rest + inner ℝ (perp ξf) dG) := by
      grind
    rw [hneg, ← h1r, hlam, hϖ, hfd, hA1, hA2]
    field_simp
    ring

/-- The three multiplicative errors `e1`, `e2`, `e3` of the dressing during the manoeuvre are small:
at most `1.41·10⁻³` for `k = 1` and at most `7.4·10⁻⁴` for `k ≥ 2`. -/
theorem manR_eps
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (δE δM : ℝ)
    (hδM : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ δM ∧
      δM ≤ δE ∧ δM ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k ∧ δM ≤ 1e-12 * T'.pl.psi0 (k + 1))
    (hEsep : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δM)
    (hEk : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δM)
    (hhessΓ : ∀ m', m' = k ∨ m' = k + 1 → ∀ u ∈ Ioc (T.pl.t k) ts,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m' u),
      DifferentiableAt ℝ (T'.GamFlat m' u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m' u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m' u)) x‖ ≤ T'.gaugeL Cn m')
    (hκC : ∀ u ∈ Icc (T.pl.t k) ts, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6 ∧
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6)
    (hcross : ∀ s ∈ Ioc (T.pl.t k) ts, T'.pl.LeverCross (T'.epsJRing Cε) k s)
    (hthrConj : 8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11)
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hlevU : ∀ u ∈ Icc (T.pl.t k) U, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u))
    (hkhatU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 1 / 2 ≤ T'.pl.khat k u)
    (hkhat0 : 0.993 ≤ T'.pl.khat k (T'.pl.manStart (k + 1)) ∧
          T'.pl.khat k (T'.pl.manStart (k + 1)) ≤ 1.0001) :
    ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      |T'.pl.Agrad k u / T'.pl.Agrad k (T'.pl.manStart (k + 1)) - 1| ≤ 0.0014 ∧
      (2 ≤ k → |T'.pl.Agrad k u / T'.pl.Agrad k (T'.pl.manStart (k + 1)) - 1| ≤ 7.36e-4) ∧
      (0.991 ≤ T'.pl.khat k u ∧ T'.pl.khat k u ≤ 1.002) ∧
      let e1 := (T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) *
            (T'.pl.Agrad k u / T'.pl.Agrad k (T'.pl.manStart (k + 1))) - 1
      let e2 := Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) u *
            (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
              (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
            feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k u) /
              (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k) - 1
      let e3 := T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
            ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) *
            T'.pl.khat k u / T'.pl.varpiS k - 1
      (k = 1 → |e1| ≤ 1.41e-3 ∧ |e2| ≤ 1.41e-3 ∧ |e3| ≤ 1.41e-3) ∧
          (2 ≤ k → |e1| ≤ 7.4e-4 ∧ |e2| ≤ 7.4e-4 ∧ |e3| ≤ 7.4e-4) := by
  have hconjChild : ∀ u ∈ Icc (T.pl.t k) ts, |T'.conjFactor (k + 1) u - 1| ≤ 1e-6 :=
    manR_conjChild K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁
      hrun hreg ts hts htk hgrow
  obtain ⟨hκ, hk1, htkeq, htms, htInk, _, _, _, hNk, _, hA4c, _, _, -, -, hxik, hΘneg, _,
      hAms, hψ₀, hψ₀1,
    _, htrk, _, hconjk, hGres, hΩms, _, hΘlaw, _, hAC, _, _, _, _, _, _, _, _, _, hcfpos,
    _, _, hκC2, _, _⟩ :=
    manR_laws K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁ hrun
        hB' hreg ts hts htk hrec hcar hgrow hms hexc δE δM hδM hhessΓ hκC hthrConj
  obtain ⟨hBud, ⟨hlad, hFan⟩, hLvl, hτ, -⟩ :=
    manR_budget K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁
        hrun hB' hreg ts hts htk helapsed hov hrec hcar hgrow hms haman hexc U hU hcapU hlevU hkhatU
  have hAhalf := manR_AgradHalf K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext hD c T' t₁ hrun hB' hreg ts hts htk helapsed hov hrec hcar hgrow hms haman hexc
  obtain ⟨-, hsz, -, hszk, -⟩ :=
    manR_sched_aux_sizes0 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
        t₁ ts hD hrun hts hrec haman
  obtain ⟨hkpos, hkcont, hrateK⟩ :=
    manR_eps_s_pot_8_aux_rateK K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext
        hD c T' t₁ hrun hB' hreg ts hts htk hrec hcar hgrow hms hexc δE δM hδM hEsep hEk hhessΓ hκC
        hcross hthrConj U hU hcapU hlevU
  set ms := T'.pl.manStart (k + 1)
  set B : ℝ := (if k = 1 then (0.0013 : ℝ) else 0.0007) with hBdef
  have hB0 : 0 < B := by rw [hBdef]; split_ifs <;> norm_num
  have hU1 : ms ≤ U := hU.1
  have hUts : U ≤ ts := hU.2
  have hUt₁ : U ≤ t₁ := hUts.trans hts.2
  have htkms : T.pl.t k < ms := htms
  have hσk : Real.sqrt 1e5 ≤ T'.pl.sigmaFlat k := by
    obtain ⟨h1, h2, -⟩ := hsz k le_rfl
    rw [h2]; exact Real.sqrt_le_sqrt h1
  have hσk0 : 0 < T'.pl.sigmaFlat k := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hσk
  have hσk316 : (316 : ℝ) ≤ T'.pl.sigmaFlat k := le_trans (by cega) hσk
  obtain ⟨-, hψ1e3, -, hs1σ⟩ := hszk hms
  have hlenU : (U - ms) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8 := by
    have h := helapsed hms
    have : (U - ms) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤
        (ts - ms) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos hψ₀ hσk0).le
    linarith
  have hlen0 : 0 ≤ U - ms := by linarith
  obtain ⟨-, _, hδMϖ, hδMψ⟩ := hδM
  have hδM0 : 0 ≤ δM := by
    have := hEk ts ⟨htk, le_rfl⟩; exact (norm_nonneg _).trans this
  obtain ⟨Bud, hBud⟩ : ∃ x : ℝ, x = Real.exp 1e-7 * B + 1e-9 := ⟨_, rfl⟩
  have hexp7 : Real.exp 1e-7 ≤ 1 + 2e-7 := by cega
  have hexp7' : 1 ≤ Real.exp 1e-7 := Real.one_le_exp (by norm_num)
  have hBudB : Bud ≤ (1 + 2e-7) * B + 1e-9 := by rw [hBud]; nlinarith [hB0]
  have hBud0 : 0 < Bud := by rw [hBud]; positivity
  have hBud1 : k = 1 → Bud ≤ 1.302e-3 := by intro h1; rw [hBdef, ite_eq_left h1] at hBudB; linarith
  have hBud2 : 2 ≤ k → Bud ≤ 7.02e-4 := by
    intro h2; rw [hBdef, ite_eq_right (by omega)] at hBudB; linarith
  have hBud139 : Bud ≤ 1.39e-3 := by
    rcases Nat.lt_or_ge k 2 with h | h <;>
        [exact (hBud1 (by omega)).trans (by norm_num); exact (hBud2 h).trans (by norm_num)]
  have hBudlt1 : Bud < 1 := by linarith
  intro u hu
  have hIms : ∀ {s}, s ∈ Icc ms U → s ∈ Icc (T.pl.t k) ts :=
    fun hs ↦ ⟨htkms.le.trans hs.1, hs.2.trans hUts⟩
  have hImsU : Icc ms u ⊆ Icc ms U := Icc_subset_Icc_right hu.2
  have huI : u ∈ Icc (T.pl.t k) ts := hIms hu
  have hApos : ∀ s ∈ Icc ms U, 0 < T'.pl.Agrad k s :=
    fun s hs ↦ lt_of_lt_of_le (by norm_num) (hAhalf s (hIms hs))
  have hAcont : ContinuousOn (T'.pl.Agrad k) (Icc ms U) := hAC.continuousOn.mono fun s hs ↦ hIms hs
  have hrateA : ∀ s ∈ Ioo ms U, ∃ rA, HasDerivAt (fun x ↦ Real.log (T'.pl.Agrad k x)) rA s ∧
      |rA| ≤ Real.exp 1e-7 * (‖T'.pl.Glt k s‖ * |T'.pl.Omega k s| / T'.pl.Agrad k s +
          (∑ i ∈ Finset.range k, T'.pl.Omega i s * Real.sin (T'.pl.phiAng i s - T'.pl.phiAng k s)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1)) + (δM +
            6.7 * δM * T'.pl.sigmaFlat k) := by
    intro s hs
    have hsI : s ∈ Icc (T.pl.t k) ts := ⟨(htkms.trans hs.1).le, (hs.2.trans_le hUts).le⟩
    have hsIo : s ∈ Ioo (T.pl.t k) ts := ⟨htkms.trans hs.1, hs.2.trans_le hUts⟩
    have hsIoc : s ∈ Ioc (T.pl.t k) ts := ⟨hsIo.1, hsIo.2.le⟩
    have hsU : s ∈ Icc ms U := ⟨hs.1.le, hs.2.le⟩
    have hsera : s ∈ Icc (T'.pl.tIn k) t₁ := ⟨htInk.trans hsI.1, hsI.2.trans hts.2⟩
    obtain ⟨-, -, hjets⟩ := hrec s hsI
    have hΩk : |T'.pl.Omega k s| ≤ 3.3 * T'.pl.sigmaFlat k := by
      obtain ⟨⟨-, -, hL, -⟩, -, -⟩ := hrec s hsI
      exact ((hL k hk1 le_rfl).1).Omega_le s ⟨hsera.1, le_rfl⟩ (by rw [htkeq]; exact hsI.1)
    exact manR_eps_s_pot_0_aux_rateAt T' k (T'.epsJRing Cε) s _ _ δM ⟨lt_of_le_of_lt htInk hsIo.1,
        lt_of_lt_of_le hs.2 hUt₁⟩
      (htrk s hsera) (hEk s hsIoc) (hΘlaw s hsIo) (hGres s hsIoc).1 (hcfpos s hsI).1 (hconjk s hsI)
        (fun i hi ↦ hjets i hi.le) hlad
      (hFan s hsU).1 (hτ s ⟨hsI.1, hs.2.le⟩) (hxik s hsera) (hΘneg s hsI) hNk
        (hAhalf s hsI) hΩk hσk0 hδM0
  have htailA : (δM + 6.7 * δM * T'.pl.sigmaFlat k) * (U - ms) ≤ 5e-10 :=
    manR_eps_s_pot_0_aux_tailA δM _ _ _ hψ₀ hσk316 hδMψ hδM0 hlen0 hlenU
  have hϖdef : T'.pl.varpiS k = T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k ms) := rfl
  have htailD : (7 / T'.pl.psi0 (k + 1) + 2) * δM * (U - ms) ≤ 5e-13 :=
    manR_eps_s_pot_0_aux_tailD δM _ _ _ _ hψ₀ hψ₀1 (by rw [hϖdef] at hδMϖ; exact hδMϖ)
      hs1σ hlen0 hlenU
  have hrateA' : ∀ s ∈ Ioo ms u, ∃ rA, HasDerivAt (fun x ↦ Real.log (T'.pl.Agrad k x)) rA s ∧
      |rA| * (U - ms) ≤ Bud := by
    intro s hs
    have hsU : s ∈ Ioo ms U := ⟨hs.1, hs.2.trans_le hu.2⟩
    obtain ⟨rA, hrA, hb⟩ := hrateA s hsU
    refine ⟨rA, hrA, ?_⟩
    have hfanB := (hFan s ⟨hsU.1.le, hsU.2.le⟩).2
    rw [hBud]
    have := manR_eps_s_pot_0_aux_combine _ _ _ _ _ _ _ hb hfanB htailA (Real.exp_pos _).le hlen0
    linarith
  have hcontLA : ContinuousOn (fun x ↦ Real.log (T'.pl.Agrad k x)) (Icc ms u) :=
    (hAcont.mono hImsU).log fun x hx ↦ (hApos x (hImsU hx)).ne'
  have hLA := manR_eps_s_pot_0_aux_inc (fun x ↦ Real.log (T'.pl.Agrad k x)) ms u U Bud hu.1 hu.2
      hBud0.le hcontLA hrateA'
  have hAu := hApos u hu
  have hAm := hApos ms ⟨le_rfl, hU1⟩
  have hratioA : T'.pl.Agrad k u / T'.pl.Agrad k ms =
      Real.exp (Real.log (T'.pl.Agrad k u) - Real.log (T'.pl.Agrad k ms)) := by
    rw [Real.exp_sub, Real.exp_log hAu, Real.exp_log hAm]
  obtain ⟨hAlo, hAhi⟩ := manR_eps_s_pot_0_aux_env _ Bud hBud0 hBudlt1 hLA
  rw [← hratioA] at hAlo hAhi
  have hwinA := manR_eps_s_pot_0_aux_windows (T'.pl.Agrad k u / T'.pl.Agrad k ms - 1) Bud
      (by linarith) (by linarith) hBud0
  have hA14 : |T'.pl.Agrad k u / T'.pl.Agrad k ms - 1| ≤ 0.0014 := hwinA.1 hBud139
  have hA736 : 2 ≤ k → |T'.pl.Agrad k u / T'.pl.Agrad k ms - 1| ≤ 7.36e-4 :=
    fun h2 ↦ hwinA.2 ((hBud2 h2).trans (by norm_num))
  have hrateD' : ∀ s ∈ Ioo ms u, ∃ rD, HasDerivAt (fun x ↦ Real.log (T'.pl.khat k x)) rD s ∧
      |rD| * (U - ms) ≤ Bud := by
    intro s hs
    have hsU : s ∈ Ioo ms U := ⟨hs.1, hs.2.trans_le hu.2⟩
    obtain ⟨rD, hrD, hb⟩ := hrateK s hsU
    refine ⟨rD, hrD, ?_⟩
    obtain ⟨-, hlvlB, -⟩ := hLvl s ⟨hsU.1.le, hsU.2.le⟩
    obtain ⟨hfan_s, -⟩ := hFan s ⟨hsU.1.le, hsU.2.le⟩
    have hG0 : 0 ≤ ‖T'.pl.Glt k s‖ * |T'.pl.Omega k s| / T'.pl.Agrad k s := by
      have := hApos s ⟨hsU.1.le, hsU.2.le⟩; positivity
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range k,
        T'.pl.Omega i s * Real.sin (T'.pl.phiAng i s - T'.pl.phiAng k s) := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      obtain ⟨-, -, h3, h4, h5⟩ := hfan_s i (Finset.mem_range.1 hi)
      exact mul_nonneg h5 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos]))
    have hσkm1 : 0 ≤ T'.pl.sigmaFlat (k - 1) := Real.sqrt_nonneg _
    have hups0 : 0 ≤ TowerEstimates.epsUpTo (T'.epsJRing Cε) k :=
      Finset.sum_nonneg fun i hi ↦ div_nonneg ((hlad i (Finset.mem_range.1 hi)).1) (by norm_num)
    have h184 : 0 ≤ 1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1) := by
      positivity
    have hXB := manR_eps_s_pot_0_aux_dropFan _ _ _ _ hlvlB
        (add_nonneg (add_nonneg hG0 hsum0) h184) hlen0
    rw [hBud]
    have := manR_eps_s_pot_0_aux_combine _ _ _ _ _ _ _ hb hXB htailD (Real.exp_pos _).le hlen0
    linarith
  have hcontLD : ContinuousOn (fun x ↦ Real.log (T'.pl.khat k x)) (Icc ms u) := hkcont.mono hImsU
  have hLD := manR_eps_s_pot_0_aux_inc (fun x ↦ Real.log (T'.pl.khat k x)) ms u U Bud hu.1 hu.2
      hBud0.le hcontLD hrateD'
  have hKu := hkpos u hu
  have hKm := hkpos ms ⟨le_rfl, hU1⟩
  have hratioK : T'.pl.khat k u / T'.pl.khat k ms =
      Real.exp (Real.log (T'.pl.khat k u) - Real.log (T'.pl.khat k ms)) := by
    rw [Real.exp_sub, Real.exp_log hKu, Real.exp_log hKm]
  obtain ⟨hKlo, hKhi⟩ := manR_eps_s_pot_0_aux_env _ Bud hBud0 hBudlt1 hLD
  rw [← hratioK] at hKlo hKhi
  have hwinK := manR_eps_s_pot_0_aux_windows (T'.pl.khat k u / T'.pl.khat k ms - 1) Bud
      (by linarith) (by linarith) hBud0
  have hK14 : |T'.pl.khat k u / T'.pl.khat k ms - 1| ≤ 0.0014 := hwinK.1 hBud139
  have hkhatWin := manR_eps_s_pot_0_aux_khatWin (T'.pl.khat k u) (T'.pl.khat k ms)
      hkhat0.1 hkhat0.2 hK14
  have hrateAD' : ∀ s ∈ Ioo ms u, ∃ r,
      HasDerivAt (fun x ↦ Real.log (T'.pl.Agrad k x) - Real.log (T'.pl.khat k x)) r s ∧
      |r| * (U - ms) ≤ Bud := by
    intro s hs
    have hsU : s ∈ Ioo ms U := ⟨hs.1, hs.2.trans_le hu.2⟩
    obtain ⟨rA, hrA, hbA⟩ := hrateA s hsU
    obtain ⟨rD, hrD, hbD⟩ := hrateK s hsU
    refine ⟨rA - rD, hrA.sub hrD, ?_⟩
    obtain ⟨-, hlvlB, -⟩ := hLvl s ⟨hsU.1.le, hsU.2.le⟩
    have habs : |rA - rD| ≤ |rA| + |rD| := abs_sub _ _
    have hsum : |rA| + |rD| ≤
        Real.exp 1e-7 * ((‖T'.pl.Glt k s‖ * |T'.pl.Omega k s| / T'.pl.Agrad k s +
            (∑ i ∈ Finset.range k, T'.pl.Omega i s *
              Real.sin (T'.pl.phiAng i s - T'.pl.phiAng k s)) +
            1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1)) +
          (T'.epsJRing Cε k * T'.pl.sigmaFlat k *
            (1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1)) +
            ∑ i ∈ Finset.range k, (|T'.pl.Omega i s| *
                |inner ℝ (Tower.unitVec (T'.pl.xi i s)) (Tower.unitVec (T'.pl.xi k s)) *
                  inner ℝ (Tower.unitVec (T'.pl.xi i s)) (perp (Tower.unitVec (T'.pl.xi k s)))| +
              T'.epsJRing Cε i * T'.pl.sigmaFlat i))) +
        ((δM + 6.7 * δM * T'.pl.sigmaFlat k) + (7 / T'.pl.psi0 (k + 1) + 2) * δM) := by
      rw [mul_add]; linarith
    have htails : ((δM + 6.7 * δM * T'.pl.sigmaFlat k) + (7 / T'.pl.psi0 (k + 1) + 2) * δM) *
        (U - ms) ≤ 1e-9 := by
      rw [add_mul]; linarith [htailA, htailD]
    have := manR_eps_s_pot_0_aux_combine _ _ _ _ _ _ _ (habs.trans hsum) hlvlB htails
        (Real.exp_pos _).le hlen0
    rw [hBud]; linarith
  have hcontLAD : ContinuousOn (fun x ↦ Real.log (T'.pl.Agrad k x) - Real.log (T'.pl.khat k x))
      (Icc ms u) := hcontLA.sub hcontLD
  have hLAD := manR_eps_s_pot_0_aux_inc _ ms u U Bud hu.1 hu.2 hBud0.le hcontLAD hrateAD'
  obtain ⟨hYlo, hYhi⟩ := manR_eps_s_pot_0_aux_env _ Bud hBud0 hBudlt1 hLAD
  have hY : Real.exp ((Real.log (T'.pl.Agrad k u) - Real.log (T'.pl.khat k u)) -
      (Real.log (T'.pl.Agrad k ms) - Real.log (T'.pl.khat k ms))) =
      (T'.pl.Agrad k u / T'.pl.Agrad k ms) * (T'.pl.khat k ms / T'.pl.khat k u) := by
    rw [show (Real.log (T'.pl.Agrad k u) - Real.log (T'.pl.khat k u)) -
        (Real.log (T'.pl.Agrad k ms) - Real.log (T'.pl.khat k ms)) =
      (Real.log (T'.pl.Agrad k u) - Real.log (T'.pl.Agrad k ms)) -
        (Real.log (T'.pl.khat k u) - Real.log (T'.pl.khat k ms)) by ring,
      Real.exp_sub, ← hratioA, ← hratioK]
    field_simp
  rw [hY] at hYlo hYhi
  obtain ⟨-, -, hjetsu⟩ := hrec u huI
  have huIoc : u ∈ Ioc (T.pl.t k) ts := ⟨lt_of_lt_of_le htkms hu.1, huI.2⟩
  obtain ⟨hE3, r, hr, hE2⟩ := manR_eps_s_lit3_6_aux_e2form T' k u δM (T'.epsJRing Cε) hκ hψ₀.ne'
    (hxik u ⟨htInk.trans huI.1, huI.2.trans hts.2⟩) (hΘneg u huI) hNk hKu hKm hAms hA4c
      (fun i hi ↦ hjetsu i hi) (hGres u huIoc).2
    (hcfpos u huI).2
  have hfeedu : ‖T'.pl.xiN (k + 1) u‖ / T'.pl.khat k u *
      (((∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
        T'.epsJRing Cε k * T'.pl.Agrad k u) / T'.pl.Agrad k u)
        ≤ 2e-5 := by
    have h := (hLvl u hu).2.2
    rw [mul_div_assoc] at h
    exact h
  have hxiK : ‖T'.pl.xiN (k + 1) u‖ ≤ 8 / T'.pl.psi0 (k + 1) * T'.pl.khat k u := by
    have hw0 : T'.pl.xiN k u ≠ 0 := hxik u ⟨htInk.trans huI.1, huI.2.trans hts.2⟩
    have hunit : ‖(‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    exact manR_eps_s_pot_0_aux_xiOverK (T'.pl.xiN (k + 1) u) _ hunit (T'.pl.psi0 (k + 1))
        (T'.pl.childC k u) hψ₀
      (by linarith) (hcapU u hu) hKu rfl
  have hrsh := manR_eps_s_pot_0_aux_rshare δM (T'.pl.Agrad k u) (T'.pl.khat k u) ‖T'.pl.xiN (k + 1)
      u‖ (T'.pl.psi0 (k + 1))
    (hAhalf u huI) hKu hxiK hδMψ hδM0 hψ₀
  have hr' : |r| ≤ 2.1e-5 := by linarith [hr, hfeedu, hrsh]
  obtain ⟨hκk, hκc⟩ := hκC2 u huI
  have hdk : |T'.conjFactor (k + 1) u - 1| ≤ 1e-6 := hconjChild u huI
  have hk2win : 2 ≤ k → |T'.pl.khat k u / T'.pl.khat k ms - 1| ≤ 7.36e-4 :=
    fun h2 ↦ hwinK.2 ((hBud2 h2).trans (by norm_num))
  have hslotA := manR_eps_s_pot_0_aux_slot (T'.pl.Agrad k u / T'.pl.Agrad k ms) _ 1 _ hA14
      hκk (by norm_num)
  have hslotA2 := fun h2 : 2 ≤ k ↦
    manR_eps_s_pot_0_aux_slot (T'.pl.Agrad k u / T'.pl.Agrad k ms) _ 1 _ (hA736 h2)
      hκk (by norm_num)
  have hslotK := manR_eps_s_pot_0_aux_slot (T'.pl.khat k u / T'.pl.khat k ms) _ 1 _ hK14
      hκc (by norm_num)
  have hslotK2 := fun h2 : 2 ≤ k ↦
    manR_eps_s_pot_0_aux_slot (T'.pl.khat k u / T'.pl.khat k ms) _ 1 _ (hk2win h2) hκc (by norm_num)
  have he2num := manR_eps_s_pot_0_aux_e2num _ r _ Bud hBud0 hYlo hYhi hr' hdk
  have heq2 : Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) u *
            (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
              (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
            feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k u) /
              (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k) - 1 =
      (T'.pl.Agrad k u / T'.pl.Agrad k ms) * (T'.pl.khat k ms / T'.pl.khat k u) * (1 - r) *
        T'.conjFactor (k + 1) u - 1 := by
    linear_combination hE2
  have heq3 : T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
          ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) * T'.pl.khat k u /
            T'.pl.varpiS k - 1 =
      (T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) * 1 *
        (T'.pl.khat k u / T'.pl.khat k ms) - 1 := by
    linear_combination hE3
  have heq1 : (T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) *
      (T'.pl.Agrad k u / T'.pl.Agrad k ms) - 1 =
      (T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) * 1 *
        (T'.pl.Agrad k u / T'.pl.Agrad k ms) - 1 := by ring
  have hE1a : |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) *
      (T'.pl.Agrad k u / T'.pl.Agrad k ms) - 1| ≤ 1.41e-3 := by
    rw [heq1]; exact hslotA.1 (by norm_num)
  have hE1b : 2 ≤ k → |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) *
      (T'.pl.Agrad k u / T'.pl.Agrad k ms) - 1| ≤ 7.4e-4 := fun hk2 ↦ by
        rw [heq1]; exact (hslotA2 hk2).2 (by norm_num)
  have hE2a : k = 1 → |Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) u *
            (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
              (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
            feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k u) /
              (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k) - 1| ≤ 1.41e-3 :=
              fun hk1 ↦ by rw [heq2]; exact he2num.1 (hBud1 hk1)
  have hE2b : 2 ≤ k → |Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) u *
            (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
              (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
            feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k u) /
              (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k) - 1| ≤ 7.4e-4 :=
              fun hk2 ↦ by rw [heq2]; exact he2num.2 (hBud2 hk2)
  have hE3a : |T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
          ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) * T'.pl.khat k u /
            T'.pl.varpiS k - 1| ≤ 1.41e-3 := by rw [heq3]; exact hslotK.1 (by norm_num)
  have hE3b : 2 ≤ k → |T'.pl.psi0 (k + 1) * T'.pl.levelScale k *
      Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
          ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) * T'.pl.khat k u /
            T'.pl.varpiS k - 1| ≤ 7.4e-4 := fun hk2 ↦ by
              rw [heq3]; exact (hslotK2 hk2).2 (by norm_num)
  refine ⟨hA14, hA736, hkhatWin, ?_⟩
  intro e1 e2 e3
  exact ⟨fun hk1 ↦ ⟨hE1a, hE2a hk1, hE3a⟩, fun hk2 ↦ ⟨hE1b hk2, hE2b hk2, hE3b hk2⟩⟩

end Chain
end Tower
end EulerBlowup.Ring
