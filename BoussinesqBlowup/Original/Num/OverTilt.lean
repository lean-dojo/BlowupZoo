/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary

public import BoussinesqBlowup.Original.ReducedSystem.LandingWindows
import BoussinesqBlowup.Original.ReducedSystem.Dressed.Parking
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
# Analytic facts about the over-tilt window

The window `[s_v, s_v + D]` after the crossing, in the variables the over-tilt certificates use.
With local time `u = s - s_v`, the target over-tilt is `otBeta`, a blend by the two smooth edges
`otH1` (over the first fifth) and `otH2` (over the last fifth) of the coast's over-tilt `C T` and
the hump `1 + σ u (1 - u/D)²`. `otPhiDot` and `otRDot` are the right-hand sides of
`Φ` and `r = V / Θ` in the window, and `overTilt_components` derives them from
the window field (5.5) of the book.

We also prove the analytic steps around the certificates: `Θ` stays positive under a lower
barrier on `r` (`theta_pos_of_slope_barrier`), the landing slope is positive for very short humps
(`slope_pos_smallD`), the landing root lies between a positive and a negative sign
(`landing_D_mem`).
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The left edge of the window, `flatStep (u / u0)`, rising from `0` to `1` over the first fifth.
-/
@[expose] def otH1 (u : ℝ) : ℝ := flatStep (u / u0)

/-- The right edge of the window, `flatStep ((u - D + u0) / u0)`, rising from `0` to `1` over the
last fifth before `u = D`. -/
@[expose] def otH2 (D u : ℝ) : ℝ := flatStep ((u - D + u0) / u0)

/-- The target over-tilt in the window: `C T (1 - H1) + (1 + σ u (1 - u/D)² (1 - H2)) H1` with
`T = tan ψ₀ / ψ₀`. -/
@[expose] def otBeta (T σv D u C H1 H2 : ℝ) : ℝ :=
  C * T * (1 - H1) + (1 + σv * u * (1 - u / D) ^ 2 * (1 - H2)) * H1

/-- The window field's denominator `√(C² + e β²)`, with `e = ψ₀²`. -/
@[expose] def otDenNF (e C β : ℝ) : ℝ := Real.sqrt (C ^ 2 + e * β ^ 2)

/-- The window equation for `Φ`: `Φ' = β / √(C² + e β²)`. -/
@[expose] def otPhiDot (e T σv D u C H1 H2 : ℝ) : ℝ :=
  otBeta T σv D u C H1 H2 / otDenNF e C (otBeta T σv D u C H1 H2)

/-- The window equation for `r = V / Θ`: `r' = C (1 - β) / √(C² + e β²) - r² / (e + C²)`. -/
@[expose] def otRDot (e T σv D u C r H1 H2 : ℝ) : ℝ :=
  C * (1 - otBeta T σv D u C H1 H2) / otDenNF e C (otBeta T σv D u C H1 H2) - r ^ 2 / (e + C ^ 2)

/-- The edge width is `1/5`: `u / u0 = 5u` and `(u - D + u0) / u0 = 5 (u - D) + 1`. -/
theorem u0_div (u D : ℝ) : u / u0 = 5 * u ∧ (u - D + u0) / u0 = 5 * (u - D) + 1 := by
  unfold u0
  constructor
  · rw [div_div_eq_mul_div, div_one]
    ring
  · rw [div_div_eq_mul_div, div_one]
    ring

/-- The manuscript's target `flatBeta` is `otBeta` with `T = tan ψ₀ / ψ₀` and the two edges. -/
theorem flatBeta_eq_otBeta (ψ₀ σv D u C : ℝ) :
    flatBeta ψ₀ σv D u C = otBeta (tan ψ₀ / ψ₀) σv D u C (otH1 u) (otH2 D u) := by
  unfold flatBeta flatHump bProfile otBeta otH1 otH2
  ring

/-- The stage field's denominator at `β` is `otDenNF`. -/
theorem otDen_flat (ψ₀ β C : ℝ) : otDen ψ₀ (β - 1) C = otDenNF (ψ₀ ^ 2) C β := by
  unfold otDenNF
  rw [(flatOverTiltField_lipschitz_den_aux ψ₀ β C).1, mul_pow]

/-- The edges lie in `[0, 1]`, `otH1` is `0` for `u ≤ 0` and `1` from `u0` on, and `otH2` is `0` up
to `D - u0` and `1` from `D` on. -/
theorem otH_regimes (D u : ℝ) :
    (0 ≤ otH1 u ∧ otH1 u ≤ 1) ∧ (0 ≤ otH2 D u ∧ otH2 D u ≤ 1) ∧
    (u ≤ 0 → otH1 u = 0) ∧ (u0 ≤ u → otH1 u = 1) ∧
    (u ≤ D - u0 → otH2 D u = 0) ∧ (D ≤ u → otH2 D u = 1) := by
  obtain ⟨h1a, h1b⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  obtain ⟨h2a, h2b⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  obtain ⟨e1, e2⟩ := u0_div u D
  refine ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold otH1
    rw [e1]
    exact flatStep_of_nonpos _ (by linarith)
  · intro h
    unfold u0 at h
    unfold otH1
    rw [e1]
    exact flatStep_of_one_le _ (by linarith)
  · intro h
    unfold u0 at h
    unfold otH2
    rw [e2]
    exact flatStep_of_nonpos _ (by linarith)
  · intro h
    unfold otH2
    rw [e2]
    exact flatStep_of_one_le _ (by linarith)

/-- Derivatives of the two edges in `u`, and of the right edge in `D`. -/
theorem otH_hasDerivAt (D u : ℝ) :
    HasDerivAt otH1 (deriv flatStep (u / u0) / u0) u ∧
    HasDerivAt (otH2 D) (deriv flatStep ((u - D + u0) / u0) / u0) u ∧
    HasDerivAt (fun D' ↦ otH2 D' u) (-(deriv flatStep ((u - D + u0) / u0) / u0)) D := by
  have hH : ∀ x, HasDerivAt flatStep (deriv flatStep x) x :=
    fun x ↦ (flatStep_hasDerivAt_aux x).differentiableAt.hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun v : ℝ ↦ v / u0) (1 / u0) u := (hasDerivAt_id u).div_const u0
    have h := (hH (u / u0)).comp u h1
    refine (h.congr_deriv ?_)
    ring
  · have h1 : HasDerivAt (fun v : ℝ ↦ (v - D + u0) / u0) (1 / u0) u :=
      (((hasDerivAt_id u).sub_const D).add_const u0).div_const u0
    have h := (hH ((u - D + u0) / u0)).comp u h1
    refine (h.congr_deriv ?_)
    ring
  · have h1 : HasDerivAt (fun D' : ℝ ↦ (u - D' + u0) / u0) (-1 / u0) D :=
      (((hasDerivAt_id D).const_sub u).add_const u0).div_const u0
    have h := (hH ((u - D + u0) / u0)).comp D h1
    refine (h.congr_deriv ?_)
    ring

/-- The equations of an undressed over-tilt trajectory on `[s_v, b]` in the certificate's variables:
`C' = Φ`, `Φ' = otPhiDot` and `r' = otRDot`, with `C ≥ C(s_v)`, `Φ ≥ Φ(s_v)` and `β ≥ 1`, provided
`Θ` stays positive on `[s_v, b]`. -/
theorem overTilt_components {ψ₀ σv D sv Cv b : ℝ} {xv : St} {y : ℝ → St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 100)
    (hCv0 : 0 < Cv) (hτ : Cv * (tan ψ₀ / ψ₀) = 1) (hσ : 0 ≤ σv) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y)
    (hb : b ∈ Ioc sv (sv + D)) (hpos : ∀ s ∈ Icc sv b, 0 < (y s).Θ) :
    y sv = xv ∧
    ContinuousOn (fun s ↦ (y s).C) (Icc sv b) ∧ ContinuousOn (fun s ↦ (y s).Φ) (Icc sv b) ∧
    ContinuousOn (fun s ↦ (y s).V / (y s).Θ) (Icc sv b) ∧
    (∀ s ∈ Ioo sv b, HasDerivAt (fun s ↦ (y s).C) ((y s).Φ) s) ∧
    (∀ s ∈ Ioo sv b, HasDerivAt (fun s ↦ (y s).Φ)
      (otPhiDot (ψ₀ ^ 2) (tan ψ₀ / ψ₀) σv D (s - sv) (y s).C (otH1 (s - sv)) (otH2 D (s - sv))) s) ∧
    (∀ s ∈ Ioo sv b, HasDerivAt (fun s ↦ (y s).V / (y s).Θ)
      (otRDot (ψ₀ ^ 2) (tan ψ₀ / ψ₀) σv D (s - sv) (y s).C ((y s).V / (y s).Θ)
        (otH1 (s - sv)) (otH2 D (s - sv))) s) ∧
    (∀ s ∈ Icc sv b, Cv ≤ (y s).C ∧ xv.Φ ≤ (y s).Φ) ∧
    (∀ s ∈ Icc sv b, 1 ≤ otBeta (tan ψ₀ / ψ₀) σv D (s - sv) (y s).C
      (otH1 (s - sv)) (otH2 D (s - sv))) := by
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  obtain ⟨hmono, hCd, hΦd, hΘd, hVd⟩ :=
    ReducedSystem.flat_parking_exists_traj_aux hψ hψ2 hCv0 hσ hxC hxΦ hy
  obtain ⟨hy0, hyc, _⟩ := hy
  have hIcc : Icc sv b ⊆ Icc sv (sv + D) := Icc_subset_Icc le_rfl hb.2
  have hIoo : Ioo sv b ⊆ Ioo sv (sv + D) := Ioo_subset_Ioo le_rfl hb.2
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv b) :=
    ((continuous_apply 0).comp_continuousOn hyc).mono hIcc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv b) :=
    ((continuous_apply 1).comp_continuousOn hyc).mono hIcc
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv b) :=
    ((continuous_apply 2).comp_continuousOn hyc).mono hIcc
  have hVc : ContinuousOn (fun s ↦ (y s).V) (Icc sv b) :=
    ((continuous_apply 3).comp_continuousOn hyc).mono hIcc
  have hrc : ContinuousOn (fun s ↦ (y s).V / (y s).Θ) (Icc sv b) :=
    hVc.div hΘc fun s hs ↦ (hpos s hs).ne'
  have hT : 0 < tan ψ₀ / ψ₀ :=
    div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hψ (by linarith [Real.pi_gt_three])) hψ
  have hβ : ∀ s, flatBeta ψ₀ σv D (s - sv) (y s).C =
      otBeta (tan ψ₀ / ψ₀) σv D (s - sv) (y s).C (otH1 (s - sv)) (otH2 D (s - sv)) :=
    fun s ↦ flatBeta_eq_otBeta _ _ _ _ _
  have hden : ∀ s, otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C - 1) (y s).C =
      otDenNF (ψ₀ ^ 2) (y s).C (otBeta (tan ψ₀ / ψ₀) σv D (s - sv) (y s).C
        (otH1 (s - sv)) (otH2 D (s - sv))) :=
    fun s ↦ by rw [otDen_flat, hβ]
  refine ⟨hy0, hCc, hΦc, hrc, fun s hs ↦ hCd s (hIoo hs), fun s hs ↦ ?_, fun s hs ↦ ?_,
    fun s hs ↦ hmono s (hIcc hs), fun s hs ↦ ?_⟩
  · have h := hΦd s (hIoo hs)
    rw [hden, hβ] at h
    exact h
  · have hΘs := (hpos s (Ioo_subset_Icc_self hs)).ne'
    have hCpos : 0 < (y s).C := lt_of_lt_of_le hCv0 (hmono s (hIcc (Ioo_subset_Icc_self hs))).1
    have hm0 : ψ₀ ^ 2 + (y s).C ^ 2 ≠ 0 := by positivity
    have hdn0 : otDenNF (ψ₀ ^ 2) (y s).C
        (otBeta (tan ψ₀ / ψ₀) σv D (s - sv) (y s).C (otH1 (s - sv)) (otH2 D (s - sv))) ≠ 0 := by
      unfold otDenNF
      exact (Real.sqrt_pos.2 (by positivity)).ne'
    refine ((hVd s (hIoo hs)).div (hΘd s (hIoo hs)) hΘs).congr_deriv ?_
    rw [hden, hβ]
    unfold otRDot feedDen
    field_simp
  · obtain ⟨⟨h10, h11⟩, ⟨_, h21⟩, -⟩ := otH_regimes D (s - sv)
    have hCge : Cv ≤ (y s).C := (hmono s (hIcc hs)).1
    have hCT : 1 ≤ (y s).C * (tan ψ₀ / ψ₀) := by
      rw [← hτ]
      exact mul_le_mul_of_nonneg_right hCge hT.le
    have hu : 0 ≤ s - sv := by linarith [hs.1]
    have hhump : 0 ≤ σv * (s - sv) * (1 - (s - sv) / D) ^ 2 * (1 - otH2 D (s - sv)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hσ hu) (sq_nonneg _)) (by linarith)
    unfold otBeta
    nlinarith [mul_nonneg (sub_nonneg.2 h11) (by linarith : (0 : ℝ) ≤ (y s).C * (tan ψ₀ / ψ₀) - 1),
      mul_nonneg hhump h10]

/-- A lower barrier `r ≥ -K` keeps `Θ` above `Θ(s_v) exp (-K (s - s_v) / C(s_v)²)` on `[s_v, b]`. -/
theorem theta_lower_bound {ψ₀ σv D sv Cv K b : ℝ} {xv : St} {y : ℝ → St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 100)
    (hCv0 : 0 < Cv) (hσ : 0 ≤ σv) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ) (hK : 0 ≤ K)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y)
    (hb : b ∈ Ioc sv (sv + D)) (hpos : ∀ s ∈ Icc sv b, 0 < (y s).Θ)
    (hbar : ∀ s ∈ Icc sv b, -K ≤ (y s).V / (y s).Θ) :
    ∀ s ∈ Icc sv b, xv.Θ * Real.exp (-(K * (s - sv) / Cv ^ 2)) ≤ (y s).Θ := by
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  obtain ⟨hmono, -, -, hΘd, -⟩ := flat_parking_exists_traj_aux hψ hψ2 hCv0 hσ hxC hxΦ hy
  obtain ⟨hy0, hyc, -⟩ := hy
  have hbI : Icc sv b ⊆ Icc sv (sv + D) := Icc_subset_Icc le_rfl hb.2
  have hCv2 : 0 < Cv ^ 2 := by positivity
  have hE : ∀ s, HasDerivAt (fun s ↦ Real.exp (K * (s - sv) / Cv ^ 2))
      (Real.exp (K * (s - sv) / Cv ^ 2) * (K / Cv ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun s ↦ K * (s - sv) / Cv ^ 2) (K / Cv ^ 2) s := by
      have := (((hasDerivAt_id s).sub_const sv).const_mul K).div_const (Cv ^ 2)
      simpa using this
    exact h1.exp
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv b) :=
    ((continuous_apply 2).comp_continuousOn hyc).mono hbI
  have hfc : ContinuousOn (fun s ↦ (y s).Θ * Real.exp (K * (s - sv) / Cv ^ 2)) (Icc sv b) :=
    hΘc.mul (fun s _ ↦ (hE s).continuousAt.continuousWithinAt)
  have hfmono : MonotoneOn (fun s ↦ (y s).Θ * Real.exp (K * (s - sv) / Cv ^ 2)) (Icc sv b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc sv b) hfc
      (f' := fun s ↦ (y s).V / feedDen ψ₀ (y s).C * Real.exp (K * (s - sv) / Cv ^ 2)
        + (y s).Θ * (Real.exp (K * (s - sv) / Cv ^ 2) * (K / Cv ^ 2))) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Ioo sv (sv + D) := ⟨hs.1, lt_of_lt_of_le hs.2 hb.2⟩
      exact ((hΘd s hs').mul (hE s)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc sv b := Ioo_subset_Icc_self hs
      have hΘs := hpos s hsI
      have hrs := hbar s hsI
      have hCs : Cv ≤ (y s).C := (hmono s (hbI hsI)).1
      have hm : Cv ^ 2 ≤ feedDen ψ₀ (y s).C := by
        unfold feedDen
        nlinarith [sq_nonneg ψ₀, hCv0]
      have hmpos : 0 < feedDen ψ₀ (y s).C := lt_of_lt_of_le hCv2 hm
      have hV : -(K * (y s).Θ) ≤ (y s).V := by
        have := (le_div_iff₀ hΘs).mp hrs
        linarith
      have hEpos : 0 < Real.exp (K * (s - sv) / Cv ^ 2) := Real.exp_pos _
      have hq : -(K * (y s).Θ) / Cv ^ 2 ≤ (y s).V / feedDen ψ₀ (y s).C := by
        have h1 : -(K * (y s).Θ) / feedDen ψ₀ (y s).C ≤ (y s).V / feedDen ψ₀ (y s).C :=
          div_le_div_of_nonneg_right hV hmpos.le
        have h2 : K * (y s).Θ / feedDen ψ₀ (y s).C ≤ K * (y s).Θ / Cv ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hK hΘs.le) hCv2 hm
        rw [neg_div] at h1 ⊢
        linarith
      have : 0 ≤ ((y s).V / feedDen ψ₀ (y s).C + (y s).Θ * (K / Cv ^ 2)) := by
        have e : (y s).Θ * (K / Cv ^ 2) = -(-(K * (y s).Θ) / Cv ^ 2) := by ring
        rw [e]
        linarith
      have := mul_nonneg this hEpos.le
      nlinarith
  intro s hs
  have h := hfmono (left_mem_Icc.2 hb.1.le) hs hs.1
  simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one] at h
  rw [hy0] at h
  have hEpos : 0 < Real.exp (K * (s - sv) / Cv ^ 2) := Real.exp_pos _
  rw [show -(K * (s - sv) / Cv ^ 2) = -(K * (s - sv) / Cv ^ 2) from rfl, Real.exp_neg]
  rw [← div_eq_mul_inv, div_le_iff₀ hEpos]
  exact h

/-- If on every initial part of the window where `Θ` is positive the barrier `r ≥ -K` holds, then
`Θ` is positive on the whole window. -/
theorem theta_pos_of_slope_barrier {ψ₀ σv D sv Cv K : ℝ} {xv : St} {y : ℝ → St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 100)
    (hCv0 : 0 < Cv) (hσ : 0 ≤ σv) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ) (hxΘ : 0 < xv.Θ) (hK : 0 ≤ K)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y)
    (hbar : ∀ b ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b, 0 < (y s).Θ) →
      ∀ s ∈ Icc sv b, -K ≤ (y s).V / (y s).Θ) :
    ∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ := by
  obtain ⟨hy0, hyc, -⟩ := id hy
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv (sv + D)) :=
    (continuous_apply 2).comp_continuousOn hyc
  have hCv2 : 0 < Cv ^ 2 := by positivity
  set L := xv.Θ * Real.exp (-(K * D / Cv ^ 2))
  have hLpos : 0 < L := mul_pos hxΘ (Real.exp_pos _)
  have hgood : ∀ b ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b, 0 < (y s).Θ) → L ≤ (y b).Θ := by
    intro b hb hposb
    have h := theta_lower_bound hψ hψ' hCv0 hσ hxC hxΦ hK hy hb hposb (hbar b hb hposb) b
      (right_mem_Icc.2 hb.1.le)
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ hxΘ.le
    apply Real.exp_le_exp.mpr
    have : K * (b - sv) / Cv ^ 2 ≤ K * D / Cv ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hb.2]) hK) hCv2.le
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨s₀, hs₀, hΘs₀⟩ := hcon
  set S := Icc sv (sv + D) ∩ (fun s ↦ (y s).Θ) ⁻¹' (Iic 0)
  have hSc : IsClosed S := hΘc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨s₀, hs₀, hΘs₀⟩
  have hSbdd : BddBelow S := ⟨sv, fun s hs ↦ hs.1.1⟩
  set t := sInf S
  have htS : t ∈ S := hSc.csInf_mem hSne hSbdd
  have htI : t ∈ Icc sv (sv + D) := htS.1
  have hΘt : (y t).Θ ≤ 0 := htS.2
  have hsvt : sv < t := by
    rcases eq_or_lt_of_le htI.1 with h | h
    · exfalso
      rw [← h, hy0] at hΘt
      linarith
    · exact h
  have hbefore : ∀ s ∈ Ico sv t, 0 < (y s).Θ := by
    intro s hs
    by_contra hneg
    push Not at hneg
    have hsS : s ∈ S := ⟨⟨hs.1, le_trans hs.2.le htI.2⟩, hneg⟩
    have := csInf_le hSbdd hsS
    linarith [hs.2]
  have hev : ∀ᶠ b in 𝓝[<] t, L ≤ (y b).Θ := by
    filter_upwards [Ioo_mem_nhdsLT hsvt] with b hb
    exact hgood b ⟨hb.1, le_trans hb.2.le htI.2⟩ (fun s hs ↦
        hbefore s ⟨hs.1, lt_of_le_of_lt hs.2 hb.2⟩)
  have htend : Tendsto (fun s ↦ (y s).Θ) (𝓝[<] t) (𝓝 ((y t).Θ)) := by
    have h := (hΘc t htI).tendsto
    rw [← nhdsWithin_Ioo_eq_nhdsLT hsvt]
    exact h.mono_left (nhdsWithin_mono _ (fun s hs ↦ ⟨hs.1.le, le_trans hs.2.le htI.2⟩))
  have := ge_of_tendsto htend hev
  linarith

/-- The crossing state of an undressed manoeuvre: `1 < s_v`, `C(s_v) = ψ₀ / tan ψ₀ ∈ (0, 1]`,
`Φ(s_v) ≥ 1`, `Θ` and `V` positive, and `σ = Φ(s_v) tan ψ₀ / ψ₀ > 0`. -/
theorem manoeuvre_crossing_state {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w Dressing.trivial) :
    1 < M.R.sv ∧ (M.R.x M.R.sv).C = ψ₀ / tan ψ₀ ∧ 0 < (M.R.x M.R.sv).C ∧ (M.R.x M.R.sv).C ≤ 1 ∧
    1 ≤ (M.R.x M.R.sv).Φ ∧ 0 < (M.R.x M.R.sv).Θ ∧ 0 < (M.R.x M.R.sv).V ∧
    M.σv = coastSigma ψ₀ (M.R.x M.R.sv) ∧ M.σv = (M.R.x M.R.sv).Φ * tan ψ₀ / ψ₀ ∧ 0 < M.σv ∧
    ψ₀ / tan ψ₀ * (tan ψ₀ / ψ₀) = 1 := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  obtain ⟨hd, -⟩ := ReducedSystem.flat_parking_exists_triv_aux
  have heps : ∀ s, |ReducedSystem.Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₃ s| ≤ 0.0015 := fun s ↦ by
        norm_num [ReducedSystem.Dressing.trivial]
  have hΛ : ∀ s, |ReducedSystem.Dressing.trivial.Λ s| ≤ 0.00032 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  have hη : ∀ s, |ReducedSystem.Dressing.trivial.ηadd s| ≤ 0.002 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  obtain ⟨h1, hC, hΘ, hV, hΦ1, hσ, hCpos, hCle⟩ :=
    stretch_bound_run_aux ⟨hB, hΘ₀⟩ ReducedSystem.Dressing.trivial hd heps hΛ hη M.R
  have hσdef : M.σv = dressedCoastSigma ψ₀ Dressing.trivial M.R.sv (M.R.x M.R.sv) := rfl
  have hσeq : M.σv = coastSigma ψ₀ (M.R.x M.R.sv) := by
    rw [hσdef]
    exact ReducedSystem.dressedCoastSigma_trivial ψ₀ M.R.sv (M.R.x M.R.sv)
  have hψ2 : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hψ2
  refine ⟨h1, hC, hCpos, hCle, hΦ1, hΘ, hV, hσeq, ?_, ?_, ?_⟩
  · rw [hσeq]
    rfl
  · rw [hσdef]
    exact hσ
  · field_simp

/-- For hump lengths `D ≤ 0.0005` the landing slope is positive, for a crossing state with `Φ ≤ 3/2`
and `r ∈ [0.2924, 0.32]`. The certificates cover `D ≥ 0.0005`. -/
theorem slope_pos_smallD {ψ₀ σv sv D r : ℝ} {xv : St} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100)
    (hC : xv.C = ψ₀ / tan ψ₀) (hΦ : 0 ≤ xv.Φ) (hΦ' : xv.Φ ≤ 3 / 2) (hΘ : 0 < xv.Θ) (hV : 0 < xv.V)
    (hσ : σv = coastSigma ψ₀ xv) (hrv : (0.2924 : ℝ) ≤ xv.V / xv.Θ) (hrv' : xv.V / xv.Θ ≤ 0.32)
    (hD : D ∈ Ioc (0 : ℝ) 0.0005)
    (hΘalong : ∀ y, IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y →
      ∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ)
    (hr : FlatLandingSlope ψ₀ σv sv Dressing.trivial xv D r) : 0 < r := by
  subst hσ
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  obtain ⟨htan0, hT1, hT2⟩ := flat_E1g_smallD_tau_aux hψ hψ'
  have hTpos : 0 < tan ψ₀ / ψ₀ := by linarith
  have hCv_eq : ψ₀ / tan ψ₀ = 1 / (tan ψ₀ / ψ₀) := by
    field_simp
  have hCv9 : 9 / 10 ≤ ψ₀ / tan ψ₀ := by
    rw [hCv_eq, le_div_iff₀ hTpos]
    linarith
  have hCvpos : 0 < ψ₀ / tan ψ₀ := by linarith
  have hCv0 : 0 < xv.C := by rw [hC]; exact hCvpos
  have hσ0 : 0 ≤ coastSigma ψ₀ xv := by
    unfold coastSigma
    rw [mul_div_assoc]
    exact mul_nonneg hΦ hTpos.le
  have hσle : coastSigma ψ₀ xv ≤ 3 / 2 * (10 / 9) := by
    unfold coastSigma
    rw [mul_div_assoc]
    exact mul_le_mul hΦ' hT2 hTpos.le (by norm_num)
  obtain ⟨hd, -⟩ := ReducedSystem.flat_parking_exists_triv_aux
  obtain ⟨y, hy, hry⟩ := hr
  obtain ⟨⟨ϑ, hϑ⟩, -, -⟩ := flat_parking_exists_angle_aux hψ hψ2 hCv0 hσ0 hD.1 rfl hΦ hΘ hy
  have hgval : FlatShootingValue ψ₀ (coastSigma ψ₀ xv) sv Dressing.trivial xv D (ϑ (sv + D)) :=
    ⟨y, ϑ, hy, hϑ, rfl⟩
  have hsmall := flat_E1g_smallD ψ₀ sv xv hψ hψ' hC hΦ hΦ' hΘ hV
  dsimp only at hsmall
  have hrv0 : 0 ≤ xv.V / xv.Θ := by linarith
  have hatan : 0.2924 - 0.32 ^ 3 / 3 ≤ arctan (xv.V / xv.Θ) := by
    have h1 := BoussinesqBlowup.self_sub_cube_le_arctan hrv0
    have h2 : (xv.V / xv.Θ) ^ 3 ≤ 0.32 ^ 3 := by
      have := hrv'
      nlinarith [mul_nonneg hrv0 hrv0, mul_nonneg hrv0 (mul_nonneg hrv0 hrv0)]
    linarith
  have hlbpos : ∀ D' ∈ Ioc (0 : ℝ) D, 0 < arctan (xv.V / xv.Θ)
      - tan ψ₀ / ψ₀ * (xv.Φ + 2 * D' / (ψ₀ / tan ψ₀)) * D' ^ 2 / 2
      - D' * (4 * coastSigma ψ₀ xv * D' / 27 + (xv.V / xv.Θ) ^ 2 / (ψ₀ / tan ψ₀) ^ 2) := by
    intro D' hD'
    have hD'0 : 0 ≤ D' := hD'.1.le
    have hD'1 : D' ≤ 0.0005 := hD'.2.trans hD.2
    have h1 : 2 * D' / (ψ₀ / tan ψ₀) ≤ 1 / 900 := by
      rw [div_le_iff₀ hCvpos]
      linarith
    have h1' : 0 ≤ 2 * D' / (ψ₀ / tan ψ₀) := div_nonneg (by linarith) hCvpos.le
    have h2 : D' ^ 2 ≤ 0.0005 ^ 2 := by nlinarith
    have hA : tan ψ₀ / ψ₀ * (xv.Φ + 2 * D' / (ψ₀ / tan ψ₀)) * D' ^ 2 / 2
        ≤ 10 / 9 * (3 / 2 + 1 / 900) * 0.0005 ^ 2 / 2 := by
      have h := mul_le_mul (mul_le_mul hT2 (add_le_add hΦ' h1) (add_nonneg hΦ h1') (by norm_num))
        h2 (sq_nonneg D') (by positivity)
      linarith
    have h3 : (xv.V / xv.Θ) ^ 2 / (ψ₀ / tan ψ₀) ^ 2 ≤ 0.13 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hrv', hrv0, hCv9]
    have h3' : 0 ≤ (xv.V / xv.Θ) ^ 2 / (ψ₀ / tan ψ₀) ^ 2 := by positivity
    have h4 : 4 * coastSigma ψ₀ xv * D' / 27 ≤ 4 * (3 / 2 * (10 / 9)) * 0.0005 / 27 := by
      have := mul_le_mul hσle hD'1 hD'0 (by norm_num)
      linarith
    have h4' : 0 ≤ 4 * coastSigma ψ₀ xv * D' / 27 := by positivity
    have hB : D' * (4 * coastSigma ψ₀ xv * D' / 27 + (xv.V / xv.Θ) ^ 2 / (ψ₀ / tan ψ₀) ^ 2)
        ≤ 0.0005 * (4 * (3 / 2 * (10 / 9)) * 0.0005 / 27 + 0.13) := by
      exact mul_le_mul hD'1 (add_le_add h4 h3) (add_nonneg h4' h3') (by norm_num)
    norm_num at hatan hA hB ⊢
    linarith
  have hlbD := hsmall D ⟨hD.1, by linarith [hD.2]⟩ hlbpos (ϑ (sv + D)) hgval
  have hgpos : 0 < ϑ (sv + D) := lt_of_lt_of_le (hlbpos D ⟨hD.1, le_rfl⟩) hlbD
  obtain ⟨hmem, htan⟩ := flat_E1f_angle_slope ψ₀ (coastSigma ψ₀ xv) sv D
      Dressing.trivial hd xv hψ hD.1
    y ϑ hy hϑ (hΘalong y hy)
  rw [hry, htan]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two hgpos hmem.2

/-- The landing root lies strictly between `Zlo` and `Zhi` when the slope is positive for all
`D ∈ (0, Zlo]`, negative at `Zhi`, and `Θ` stays positive for `D ≤ Dmax`. -/
theorem landing_D_mem {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w Dressing.trivial) (hM : M.IsLanding) {Zlo Zhi Dmax : ℝ}
    (hZlo0 : 0 < Zlo) (hZZ : Zlo < Zhi) (hZD : Zhi ≤ Dmax)
    (hΘ : ∀ D ∈ Ioc 0 Dmax, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ M.σv D M.R.sv Dressing.trivial (M.R.x M.R.sv) y →
      ∀ s ∈ Icc M.R.sv (M.R.sv + D), 0 < (y s).Θ)
    (hpos : ∀ D ∈ Ioc 0 Zlo, ∀ r,
      FlatLandingSlope ψ₀ M.σv M.R.sv Dressing.trivial (M.R.x M.R.sv) D r → 0 < r)
    (hneg : ∀ r, FlatLandingSlope ψ₀ M.σv M.R.sv Dressing.trivial (M.R.x M.R.sv) Zhi r → r < 0) :
    M.D ∈ Ioo Zlo Zhi := by
  obtain ⟨hd, -⟩ := ReducedSystem.flat_parking_exists_triv_aux
  have heps : ∀ s, |ReducedSystem.Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₃ s| ≤ 0.0015 := fun s ↦ by
        norm_num [ReducedSystem.Dressing.trivial]
  have hΛ : ∀ s, |ReducedSystem.Dressing.trivial.Λ s| ≤ 0.00032 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  have hη : ∀ s, |ReducedSystem.Dressing.trivial.ηadd s| ≤ 0.002 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  obtain ⟨Dstar, hDmem, hroot⟩ :=
    additive_firstRoot_exists_generic_aux hbox hd heps hΛ hη M.R hZlo0 hZZ hZD hΘ hpos hneg
  have hM' : IsFlatFirstRoot ψ₀ (dressedCoastSigma ψ₀ Dressing.trivial M.R.sv (M.R.x M.R.sv)) M.R.sv
      Dressing.trivial (M.R.x M.R.sv) M.D := hM
  rw [realized_landing_cost_small_root_unique_aux hM' hroot]
  exact hDmem

end BoussinesqBlowup.Num
