/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Stage1Basics

public import AffineCore.Skeleton.Statement.StageAnalysis.Identities
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Gauge.Proofs.TimeRegularity.AngleFormSums
import AffineCore.Skeleton.Framework.StageAux.SteerAlong
import AffineCore.Skeleton.Proofs.StageAnalysis.CovectorTransport

/-!
# Lemma 4.1 (ii): the polar rates

We prove `TiltRatesStatement`: the rate of `log ‖ζ_j‖` is `rhoDotExpr`, the polar angle of layer `j`
moves at `-ψ' - Σ_j`, the angles between layers move at the differences of their `Σ`, every angle is
the sum of the relative tilts in between, and the angle from the base moves at `-Σ_j`. The helpers
compute the inner products of the strain below with polar vectors.
-/

public section

noncomputable section

open Real Set Filter Topology
open BoussinesqBlowup

namespace AffineCore
namespace StageAnalysis

namespace TiltRatesStatement

/-- `⟨e(a), e(b)^⊥⟩ = sin(b - a)` for the unit vectors `e(a) = unitAt a`. -/
private theorem inner_unitAt_perp_unitAt (a b : ℝ) :
    inner ℝ (Mat2.unitAt a) (Mat2.perp (Mat2.unitAt b)) = Real.sin (b - a) := by
  obtain ⟨ha0, ha1⟩ := Mat2.unitAt_coord a
  obtain ⟨hb0, hb1⟩ := Mat2.unitAt_coord b
  obtain ⟨p0, p1⟩ := Mat2.perp_coord (Mat2.unitAt b)
  rw [inner_coord, p0, p1, ha0, ha1, hb0, hb1, Real.sin_sub]
  ring

/-- `⟨v^⊥⊥, v⟩ = -‖v‖^2`. -/
private theorem inner_perp_perp_self (v : R2) :
    inner ℝ (Mat2.perp (Mat2.perp v)) v = -‖v‖ ^ 2 := by
  obtain ⟨p0, p1⟩ := Mat2.perp_coord (Mat2.perp v)
  obtain ⟨q0, q1⟩ := Mat2.perp_coord v
  rw [inner_coord, p0, p1, q0, q1, normSq_coord]
  ring

/-- `⟨v^⊥, w⟩ = v_0 w_1 - v_1 w_0`. -/
private theorem inner_perp_left (v w : R2) : inner ℝ (Mat2.perp v) w =
    v 0 * w 1 - v 1 * w 0 := by
  obtain ⟨p0, p1⟩ := Mat2.perp_coord v
  rw [inner_coord, p0, p1]
  ring

/-- The derivative of `log ‖ζ‖` is `⟨ζ, ζ'⟩ / ‖ζ‖^2` where `ζ ≠ 0`. -/
private theorem hasDerivWithinAt_logNorm {ζ : ℝ → R2} {ζ' : R2} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt ζ ζ' s t) (h0 : ζ t ≠ 0) :
    HasDerivWithinAt (fun x ↦ Real.log ‖ζ x‖) (inner ℝ (ζ t) ζ' / ‖ζ t‖ ^ 2) s t := by
  have hsq : HasDerivWithinAt (fun x ↦ ‖ζ x‖ ^ 2) (2 * inner ℝ (ζ t) ζ') s t := h.norm_sq
  have hne : ‖ζ t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have hlog := (hsq.log hne).div_const 2
  have hfun : (fun x ↦ Real.log (‖ζ x‖ ^ 2) / 2) = fun x ↦ Real.log ‖ζ x‖ := by norm_num
  rw [hfun] at hlog
  refine hlog.congr_deriv ?_
  field_simp

/-- For a curve in polar form `ζ = ‖ζ‖ e(φ)` with `ζ ≠ 0`, the derivative of the angle is `φ' = (ζ_1
ζ'_0 - ζ_0 ζ'_1) / ‖ζ‖^2`. -/
private theorem tilt_deriv_eq {ζ : ℝ → R2} {φ : ℝ → ℝ} {ζ' : R2} {φ' : ℝ}
    {s : Set ℝ} {t : ℝ}
    (hζ : HasDerivWithinAt ζ ζ' s t) (hφ : HasDerivWithinAt φ φ' s t)
    (hu : UniqueDiffWithinAt ℝ s t)
    (hpol : ∀ x ∈ s, ζ x = ‖ζ x‖ • Mat2.unitAt (φ x)) (h0 : ζ t ≠ 0) :
    φ' = (ζ t 1 * ζ' 0 - ζ t 0 * ζ' 1) / ‖ζ t‖ ^ 2 := by
  have hne : ‖ζ t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have hr : HasDerivWithinAt (fun x ↦ ‖ζ x‖)
      (2 * inner ℝ (ζ t) ζ' / (2 * Real.sqrt (‖ζ t‖ ^ 2))) s t := by
    have := (hζ.norm_sq).sqrt hne
    have hfun : (fun x ↦ Real.sqrt (‖ζ x‖ ^ 2)) = fun x ↦ ‖ζ x‖ := by norm_num
    rwa [hfun] at this
  set r' : ℝ := 2 * inner ℝ (ζ t) ζ' / (2 * Real.sqrt (‖ζ t‖ ^ 2))
  have hc0 : ∀ x ∈ s, ζ x 0 = ‖ζ x‖ * Real.sin (φ x) := fun x hx ↦ by
    conv_lhs => rw [hpol x hx]
    rw [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord (φ x)).1]
  have hc1 : ∀ x ∈ s, ζ x 1 = ‖ζ x‖ * Real.cos (φ x) := fun x hx ↦ by
    conv_lhs => rw [hpol x hx]
    rw [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord (φ x)).2]
  -- `t` lies in the closure of `s`, so the polar form passes to `t` by continuity.
  have : (𝓝[s] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu.mem_closure
  have hc0t : ζ t 0 = ‖ζ t‖ * Real.sin (φ t) :=
    tendsto_nhds_unique (Tower.hasDerivWithinAt_apply_coord hζ 0).continuousWithinAt.tendsto
      ((hr.continuousWithinAt.mul (Real.continuous_sin.continuousAt.comp_continuousWithinAt
        hφ.continuousWithinAt)).tendsto.congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hc0 x hx).symm))
  have hc1t : ζ t 1 = ‖ζ t‖ * Real.cos (φ t) :=
    tendsto_nhds_unique (Tower.hasDerivWithinAt_apply_coord hζ 1).continuousWithinAt.tendsto
      ((hr.continuousWithinAt.mul (Real.continuous_cos.continuousAt.comp_continuousWithinAt
        hφ.continuousWithinAt)).tendsto.congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hc1 x hx).symm))
  have hd0 : ζ' 0 = r' * Real.sin (φ t) + ‖ζ t‖ * (Real.cos (φ t) * φ') := by
    have h1 : HasDerivWithinAt (fun x ↦ ζ x 0) (ζ' 0) s t := Tower.hasDerivWithinAt_apply_coord hζ 0
    have h2 : HasDerivWithinAt (fun x ↦ ‖ζ x‖ * Real.sin (φ x))
        (r' * Real.sin (φ t) + ‖ζ t‖ * (Real.cos (φ t) * φ')) s t :=
      hr.mul ((Real.hasDerivAt_sin (φ t)).comp_hasDerivWithinAt t hφ)
    have h2' : HasDerivWithinAt (fun x ↦ ζ x 0) (r' * Real.sin (φ t) +
        ‖ζ t‖ * (Real.cos (φ t) * φ')) s t :=
      h2.congr (fun x hx ↦ hc0 x hx) hc0t
    exact hu.eq_deriv _ h1 h2'
  have hd1 : ζ' 1 = r' * Real.cos (φ t) + ‖ζ t‖ * (-Real.sin (φ t) * φ') := by
    have h1 : HasDerivWithinAt (fun x ↦ ζ x 1) (ζ' 1) s t := Tower.hasDerivWithinAt_apply_coord hζ 1
    have h2 : HasDerivWithinAt (fun x ↦ ‖ζ x‖ * Real.cos (φ x))
        (r' * Real.cos (φ t) + ‖ζ t‖ * (-Real.sin (φ t) * φ')) s t :=
      hr.mul ((Real.hasDerivAt_cos (φ t)).comp_hasDerivWithinAt t hφ)
    have h2' : HasDerivWithinAt (fun x ↦ ζ x 1) (r' * Real.cos (φ t) +
        ‖ζ t‖ * (-Real.sin (φ t) * φ')) s t :=
      h2.congr (fun x hx ↦ hc1 x hx) hc1t
    exact hu.eq_deriv _ h1 h2'
  have hsc := Real.sin_sq_add_cos_sq (φ t)
  rw [eq_div_iff hne, hd0, hd1, hc0t, hc1t]
  linear_combination (-(φ' * ‖ζ t‖ ^ 2)) * hsc

/-- `⟨D v, w⟩` for the strain below: `ψ'` times `⟨v^⊥, w⟩` plus the shears `ρ_i Ω_i ⟨ê_i, v⟩ ⟨ê_i^⊥,
w⟩` of the layers `1 ≤ i < m`. -/
private theorem inner_Dbelow (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (t : ℝ) (v w : R2) :
    inner ℝ (S.Dbelow P N1 k m t v) w =
      S.psidot t * inner ℝ (Mat2.perp v) w +
        ∑ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t * S.Omega i t *
          (inner ℝ (S.ehat i t) v * inner ℝ (Mat2.perp (S.ehat i t)) w) := by
  unfold SkeletonReadout.Dbelow
  rw [add_apply, smul_apply, Mat2.rotGen_apply,
    sum_apply, inner_add_left, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [smul_apply, Mat2.outer_apply, real_inner_smul_left, real_inner_smul_left]

/-- `⟨D (r e(a)), r e(a)⟩ = -r^2 ∑ ρ_i Ω_i sin(a - φ_i) cos(a - φ_i)`, the part of the strain that
stretches a covector at angle `a`. -/
private theorem inner_Dbelow_self (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (t r a : ℝ) :
    inner ℝ (S.Dbelow P N1 k m t (r • Mat2.unitAt a)) (r • Mat2.unitAt a) =
      -(r ^ 2 * ∑ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t * S.Omega i t *
        Real.sin (a - S.phi i t) * Real.cos (a - S.phi i t)) := by
  rw [inner_Dbelow, Mat2.perp_smul, real_inner_smul_left,
    real_inner_smul_right, Mat2.inner_perp_self]
  simp only [mul_zero, zero_add]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have he : S.ehat i t = Mat2.unitAt (S.phi i t) := by
    unfold SkeletonReadout.ehat; rw [ite_eq_right (by omega)]
  rw [he, real_inner_smul_right, real_inner_smul_right,
      Skeleton.StageAux.SteerAlong.inner_unitAt_unitAt,
    Skeleton.StageAux.SteerAlong.inner_perp_unitAt_unitAt]
  ring

/-- `⟨D (r e(a))^⊥, r e(a)⟩ = -ψ' r^2 - r^2 ∑ ρ_i Ω_i sin^2(a - φ_i)`, the part of the strain that
turns a covector at angle `a`. -/
private theorem inner_Dbelow_perp (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (t r a : ℝ) :
    inner ℝ (S.Dbelow P N1 k m t (Mat2.perp (r • Mat2.unitAt a))) (r • Mat2.unitAt a) =
      -(S.psidot t * r ^ 2) - r ^ 2 * ∑ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t * S.Omega i t *
        Real.sin (a - S.phi i t) ^ 2 := by
  rw [inner_Dbelow, inner_perp_perp_self, norm_smul,
    Skeleton.StageAux.Stage1Basics.norm_unitAt, mul_one, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
      sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · ring
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have he : S.ehat i t = Mat2.unitAt (S.phi i t) := by
    unfold SkeletonReadout.ehat; rw [ite_eq_right (by omega)]
  rw [he, Mat2.perp_smul, real_inner_smul_right, real_inner_smul_right,
    inner_unitAt_perp_unitAt,
      Skeleton.StageAux.SteerAlong.inner_perp_unitAt_unitAt]
  ring

/-- For a layer `i ≥ 1` the tilt of the readout is the angle `φ_i`. -/
theorem tilt_eq (S : SkeletonReadout) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
    S.tilt i t = S.phi i t := by
  unfold SkeletonReadout.tilt; rw [ite_eq_right (by omega)]

/-- For layers `i, j ≥ 1` the angle between them is `φ_j - φ_i`. -/
theorem thetaPair_eq (S : SkeletonReadout) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (t : ℝ) : S.thetaPair i j t = S.phi j t - S.phi i t := by
  unfold SkeletonReadout.thetaPair
  rw [tilt_eq S hi, tilt_eq S hj]

/-- The relative tilts telescope: `∑_{q ∈ [2, j]} ϑ_q = tilt_j - tilt_1`. -/
private theorem sum_vartheta_Icc (S : SkeletonReadout) (t : ℝ) :
    ∀ j : ℕ, 1 ≤ j → ∑ q ∈ Finset.Icc 2 j, S.vartheta q t = S.tilt j t - S.tilt 1 t := by
  intro j hj
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with hn | hn
    · have : n = 0 := by omega
      subst this
      simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih hn]
      unfold SkeletonReadout.vartheta
      simp only [Nat.add_sub_cancel]
      ring

/-- In polar form, `⟨ζ_j, -D^T ζ_j⟩ / ‖ζ_j‖^2` equals `rhoDotExpr`, the rate of `log ‖ζ_j‖`. -/
private theorem rho_value (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (hpol : S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)) (h0 : S.zeta j t ≠ 0) :
    inner ℝ (S.zeta j t)
        (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t))) / ‖S.zeta j t‖ ^ 2 =
      S.rhoDotExpr P N1 k j t := by
  have hr0 : ‖S.zeta j t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have key := inner_Dbelow_self S P N1 k j t ‖S.zeta j t‖ (S.phi j t)
  rw [← hpol] at key
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, key, neg_neg,
    mul_div_cancel_left₀ _ hr0]
  unfold SkeletonReadout.rhoDotExpr
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [thetaPair_eq S (Finset.mem_Ico.1 hi).1 hj]

/-- In polar form, the angular rate of `-D^T ζ_j` equals `-ψ' - Σ_j`. -/
private theorem phi_value (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (hpol : S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)) (h0 : S.zeta j t ≠ 0) :
    (S.zeta j t 1 * (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t))) 0 -
        S.zeta j t 0 * (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t))) 1) /
        ‖S.zeta j t‖ ^ 2 =
      -S.psidot t - S.SigmaK P N1 k j t := by
  have hr0 : ‖S.zeta j t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have key := inner_Dbelow_perp S P N1 k j t ‖S.zeta j t‖ (S.phi j t)
  rw [← hpol] at key
  have hnum : S.zeta j t 1 * (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t))) 0 -
      S.zeta j t 0 * (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t))) 1 =
      inner ℝ (S.Dbelow P N1 k j t (Mat2.perp (S.zeta j t))) (S.zeta j t) := by
    rw [PiLp.neg_apply, PiLp.neg_apply, ← ContinuousLinearMap.adjoint_inner_right,
      inner_perp_left]
    ring
  rw [hnum, key]
  unfold SkeletonReadout.SigmaK
  rw [show (-(S.psidot t * ‖S.zeta j t‖ ^ 2) - ‖S.zeta j t‖ ^ 2 *
      ∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * S.Omega i t *
        Real.sin (S.phi j t - S.phi i t) ^ 2) =
      ‖S.zeta j t‖ ^ 2 * (-S.psidot t -
      ∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * S.Omega i t *
        Real.sin (S.phi j t - S.phi i t) ^ 2) by ring,
    mul_div_cancel_left₀ _ hr0]
  congr 1
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [thetaPair_eq S (Finset.mem_Ico.1 hi).1 hj]

/-- If the first planting time is `1` and the stage times chain as in the timeline, every planting
time is at least `1`. -/
theorem one_le_tIn {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h1 : S.tIn 1 = 1)
    (hch : ∀ m : ℕ, 1 ≤ m →
      S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1) ∧
      S.tB m < S.Tstar ∧ 0 < S.Gam P N1 k m ∧ 0 < SkeletonReadout.Lam P N1 k m ∧
      S.tOne m = S.tA m + (S.Gam P N1 k m)⁻¹ ∧
      S.tB m = S.tOne m + (S.Gam P N1 k m)⁻¹ * (1 + (SkeletonReadout.Lam P N1 k m)⁻¹)) :
    ∀ j : ℕ, 1 ≤ j → 1 ≤ S.tIn j := by
  intro j hj
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; rw [h1]
    · obtain ⟨a, b, c, d, -⟩ := hch n hpos
      have := ih hpos
      rw [← d]; linarith

/-- The angle from the base to layer `j ≥ 1` is `φ_j + ψ`. -/
private theorem thetaPair_zero (S : SkeletonReadout) {j : ℕ} (hj : 1 ≤ j) :
    S.thetaPair 0 j = fun x ↦ S.phi j x + S.psi x := by
  funext x
  unfold SkeletonReadout.thetaPair SkeletonReadout.tilt
  rw [ite_eq_right (by omega), ite_eq_left rfl]
  ring

end TiltRatesStatement

open StageAnalysis.TiltRatesStatement in
/-- For every readout with the facts of Lemma S, part (ii) of Lemma 4.1 holds. Derived from part
(i), `CovectorTransportStatement.proof`. -/
theorem TiltRatesStatement.proof : TiltRatesStatement := by
  intro W P ε N1 k S hW hP hS
  have hI : CovectorTransport P N1 k S := CovectorTransportStatement.proof W P ε N1 k S hW hP hS
  have h1 : ∀ j : ℕ, 1 ≤ j → ∀ t ∈ S.Iwin j,
      HasDerivWithinAt (S.rho j) (S.rhoDotExpr P N1 k j t) (S.Iwin j) t ∧
      HasDerivWithinAt (S.phi j) (-S.psidot t - S.SigmaK P N1 k j t) (S.Iwin j) t := by
    intro j hj t ht
    have hζ := hI j hj t ht
    obtain ⟨_, hcj⟩ := hS.c j hj
    have hpol : ∀ x ∈ S.Iwin j, S.zeta j x = ‖S.zeta j x‖ • Mat2.unitAt (S.phi j x) :=
      fun x hx ↦ (hcj x hx).1
    have h0 : S.zeta j t ≠ 0 := by
      intro h
      have hlen := (hcj t ht).2.2.1
      rw [h, norm_zero] at hlen
      exact absurd hlen (not_le.2 hW.zetaLo_pos)
    refine ⟨?_, ?_⟩
    · exact (hasDerivWithinAt_logNorm hζ h0).congr_deriv
        (rho_value S P N1 k hj (hpol t ht) h0)
    · obtain ⟨hJ, _⟩ := hS.junctions
      obtain ⟨_, _, _, hφC, _⟩ := hJ j hj
      have hφd : HasDerivWithinAt (S.phi j) (derivWithin (S.phi j) (S.Iwin j) t) (S.Iwin j) t :=
        ((hφC.differentiableOn (by simp)) t ht).hasDerivWithinAt
      obtain ⟨_, _, hb, _⟩ := hS.b
      obtain ⟨h12, h23, h34, _, h45, _⟩ := hb j hj
      have hlt : S.tIn j < S.Tstar := by linarith
      have hu : UniqueDiffWithinAt ℝ (S.Iwin j) t := uniqueDiffOn_Ico _ _ t ht
      have hval := tilt_deriv_eq hζ hφd hu hpol h0
      rw [phi_value S P N1 k hj (hpol t ht) h0] at hval
      rwa [hval] at hφd
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro i j hi1 hj1 t hti htj
    have hφi := (h1 i hi1 t hti).2
    have hφj := (h1 j hj1 t htj).2
    have hfun : S.thetaPair i j = fun x ↦ S.phi j x - S.phi i x :=
      funext fun x ↦ thetaPair_eq S hi1 hj1 x
    rw [hfun]
    exact ((hφj.mono inter_subset_right).sub (hφi.mono inter_subset_left)).congr_deriv (by ring)
  · intro j hj t
    rw [sum_vartheta_Icc S t j hj]
    unfold SkeletonReadout.thetaPair
    ring
  · intro i j _ hij t
    rw [AffineCore.TimeRegularity.AngleFormSumsStatement.sum_vartheta_Ioc_417i S t i j hij]
    unfold SkeletonReadout.thetaPair
    ring
  · intro j hj t ht ht0
    have hφ := (h1 j hj t ht).2
    obtain ⟨-, hψ, -, -⟩ := hS.a
    obtain ⟨-, hb1, hb, -⟩ := hS.b
    have hsub : S.Iwin j ⊆ Ico 0 S.Tstar := by
      intro x hx
      have := one_le_tIn hb1 hb j hj
      exact ⟨by linarith [hx.1], hx.2⟩
    have hψ' : HasDerivWithinAt S.psi (S.psidot t) (S.Iwin j) t := (hψ t ht0).mono hsub
    rw [thetaPair_zero S hj]
    exact (hφ.add hψ').congr_deriv (by ring)

end StageAnalysis
end AffineCore
