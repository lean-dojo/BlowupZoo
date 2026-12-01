/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.OrderZero
import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Gauge.Framework.Ladder.Profile
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Skeleton.Proofs.ScheduleFactsClosed
import AffineCore.Gauge.Proofs.TimeRegularity.PairAngleSizes
import BoussinesqBlowup.Hypotheses
import CAS.CEGA
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Order zero size Z6: the top pair and the steer prescription

The top pair `(Θ, Ω̂)` of stage `l` is bounded by `(1 + Ĉ_Ω)` times the amplitude, and the steer
prescription `Zsteer` is smooth and bounded by its size, with derivatives bounded through the
profile constants of `η` and `η₂` (`SizesZ6Closed.proof`).
-/

public section

open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

open BoussinesqBlowup Set
open scoped ContDiff

namespace SizesZ6Closed

/-- The stage window `Wwin l` lies in `Iwin l`. -/
private theorem Wwin_subset {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l) :
    S.Wwin l ⊆ S.Iwin l := by
  obtain ⟨_, _, hm, _⟩ := hb
  obtain ⟨_, _, _, _, hT, _⟩ := hm l hl
  intro t ht
  exact ⟨ht.1, lt_of_le_of_lt ht.2 hT⟩

/-- Growth and blend lie in the window of stage `l`. -/
private theorem GBl_subset {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l) :
    S.Gwin l ∪ S.Blwin l ⊆ S.Iwin l := by
  obtain ⟨_, _, hm, _⟩ := hb
  obtain ⟨hIA, hA1, h1B, _, hT, _⟩ := hm l hl
  intro t ht
  rcases ht with ht | ht
  · exact ⟨ht.1, by linarith [ht.2]⟩
  · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A negative `Θ` with `|Θ| ≤ e^c N^(-7/8)` forces `N > 0`. -/
private theorem N_pos {Θ c Nl : ℝ} (hΘ : Θ < 0)
    (hb : |Θ| ≤ Real.exp c * Nl ^ (-(7 / 8 : ℝ))) :
    0 < Nl := by
  by_contra hN
  have habs : 0 < |Θ| := abs_pos.mpr hΘ.ne
  have hexp : 0 < Real.exp c := Real.exp_pos c
  rcases lt_or_eq_of_le (not_lt.mp hN) with hneg | hzero
  · have hcos : Real.cos (-(7 / 8 : ℝ) * Real.pi) < 0 := by cega
    have hr : Nl ^ (-(7 / 8 : ℝ)) < 0 := by
      rw [Real.rpow_def_of_neg hneg]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hcos
    have : Real.exp c * Nl ^ (-(7 / 8 : ℝ)) < 0 := mul_neg_of_pos_of_neg hexp hr
    linarith
  · rw [hzero, Real.zero_rpow (by norm_num)] at hb
    linarith

/-- `|Ytop| ≤ |Θ| + |Ω̂|`. -/
private theorem norm_Ytop (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (l : ℕ) (t : ℝ) :
    ‖S.Ytop P N1 l t‖ ≤ ‖S.Theta l t‖ + ‖S.OmegaHat P N1 l t‖ := by
  unfold SkeletonReadout.Ytop
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul, norm_smul, iteratedFDeriv_iterPartial_aux2,
      iteratedFDeriv_iterPartial_aux2, mul_one, mul_one]

/-- `|σ Ω / N| ≤ C P` from `|Ω| ≤ C N P / σ`. -/
private theorem hat_le {Ω C Nl Pl σ : ℝ} (hσ : 0 < σ) (hN : 0 < Nl)
    (h : |Ω| ≤ C * Nl * Pl / σ) : ‖σ * Ω / Nl‖ ≤ C * Pl := by
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hN, div_le_iff₀ hN]
  have h' : |Ω| * σ ≤ C * Nl * Pl := (le_div_iff₀ hσ).mp h
  nlinarith

/-- The steer prescription in closed form: `(ζ_l(t₁))₀ (1 - η(Γ_l (t - t₁))) - λ_l |ζ_l(t₁)| η₂(X_l
(t - t₁) - L_l)`. -/
private theorem Zsteer_eq (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (l : ℕ) :
    S.Zsteer P N1 k l = fun t ↦
      (S.zeta l (S.tOne l)) 0 * (1 - P.eta (S.Gam P N1 k l * (t - S.tOne l))) -
        S.lam l * ‖S.zeta l (S.tOne l)‖ *
          P.eta2 ((SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l) *
            (t - (S.tOne l + (S.Gam P N1 k l)⁻¹))) := by
  funext t
  simp only [SkeletonReadout.Zsteer, SkeletonReadout.ZsteerAt]
  have h : SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l * (t - S.tOne l - (S.Gam P N1 k l)⁻¹) =
      SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l * (t - (S.tOne l + (S.Gam P N1 k l)⁻¹)) := by
    linarith
  rw [h]

/-- The derivatives of such a prescription, by the chain rule on the two smooth steps. -/
private theorem iteratedDeriv_Z (eta eta2 : ℝ → ℝ) (heta : ContDiff ℝ ∞ eta)
    (heta2 : ContDiff ℝ ∞ eta2) (c c₂ gam X t1 t0 : ℝ) (kk : ℕ) (t : ℝ) :
    iteratedDeriv kk (fun s ↦ c * (1 - eta (gam * (s - t1))) - c₂ * eta2 (X * (s - t0))) t =
      (if kk = 0 then c else 0) - c * (gam ^ kk * iteratedDeriv kk eta (gam * (t - t1))) -
        c₂ * (X ^ kk * iteratedDeriv kk eta2 (X * (t - t0))) := by
  have h1 : ContDiff ℝ ∞ (fun s ↦ eta (gam * (s - t1))) :=
    heta.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h2 : ContDiff ℝ ∞ (fun s ↦ eta2 (X * (s - t0))) :=
    heta2.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hA : ContDiff ℝ ∞ (fun s ↦ c * (1 - eta (gam * (s - t1)))) :=
    contDiff_const.mul (contDiff_const.sub h1)
  have hB : ContDiff ℝ ∞ (fun s ↦ c₂ * eta2 (X * (s - t0))) := contDiff_const.mul h2
  have e1 : (fun s ↦ c * (1 - eta (gam * (s - t1))) - c₂ * eta2 (X * (s - t0))) =
      (fun s ↦ c * (1 - eta (gam * (s - t1)))) - fun s ↦ c₂ * eta2 (X * (s - t0)) := rfl
  rw [e1, iteratedDeriv_sub (hA.contDiffAt.of_le (by exact_mod_cast le_top))
    (hB.contDiffAt.of_le (by exact_mod_cast le_top))]
  rw [iteratedDeriv_const_mul c
      ((contDiff_const.sub h1).contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedDeriv_const_mul c₂ (h2.contDiffAt.of_le (by exact_mod_cast le_top))]
  have e2 : (fun s ↦ 1 - eta (gam * (s - t1))) = (fun _ ↦ (1 : ℝ)) - fun s ↦
      eta (gam * (s - t1)) := rfl
  rw [e2, iteratedDeriv_sub (contDiff_const.contDiffAt)
      (h1.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedDeriv_const, iteratedDeriv_profile eta heta gam t1 kk t,
      iteratedDeriv_profile eta2 heta2 X t0 kk t]
  by_cases hk : kk = 0 <;> simp only [hk, ite_true, ite_false] <;> ring

/-- A prescription `c (1 - η(γ (s - t₁))) - c₂ η₂(X (s - t₀))` with `|c| ≤ A₁`, `|c₂| ≤ A₂` and
`0 < γ ≤ X` is smooth, at most `A₁ + A₂ H₂`, and has derivatives bounded by the profile constants.
-/
private theorem profile_bounds (eta eta2 : ℝ → ℝ) (heta : ContDiff ℝ ∞ eta)
    (heta2 : ContDiff ℝ ∞ eta2) (etaN eta2N : ℕ → ℝ) (H2 : ℝ)
    (h01 : ∀ x : ℝ, 0 ≤ eta x ∧ eta x ≤ 1) (hone : 1 ≤ etaN 0)
    (hetaN : ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n eta x‖ ≤ etaN n)
    (heta2N : ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n eta2 x‖ ≤ eta2N n)
    (hH2 : ∀ x : ℝ, |eta2 x| ≤ H2)
    (c c₂ gam X t1 t0 A₁ A₂ u v : ℝ) (huv : u < v) (hc : |c| ≤ A₁) (hc₂ : |c₂| ≤ A₂)
    (hgam : 0 < gam) (hX : gam ≤ X) :
    ContDiffOn ℝ ∞ (fun s ↦ c * (1 - eta (gam * (s - t1))) - c₂ * eta2 (X * (s - t0))) (Icc u v) ∧
    ∀ t ∈ Icc u v,
      ‖(fun s ↦ c * (1 - eta (gam * (s - t1))) - c₂ * eta2 (X * (s - t0))) t‖ ≤ A₁ + A₂ * H2 ∧
      ∀ kk : ℕ,
        ‖iteratedDerivWithin kk (fun s ↦ c * (1 - eta (gam * (s - t1))) - c₂ * eta2 (X * (s - t0)))
            (Icc u v) t‖ ≤ (A₁ * etaN kk + A₂ * eta2N kk) * X ^ kk := by
  have hsm : ContDiff ℝ ∞ (fun s ↦ c * (1 - eta (gam * (s - t1))) - c₂ * eta2 (X * (s - t0))) :=
    (contDiff_const.mul (contDiff_const.sub
      (heta.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))).sub
      (contDiff_const.mul (heta2.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hA₁ : 0 ≤ A₁ := (abs_nonneg c).trans hc
  have hA₂ : 0 ≤ A₂ := (abs_nonneg c₂).trans hc₂
  have hX0 : 0 ≤ X := hgam.le.trans hX
  refine ⟨hsm.contDiffOn, fun t ht ↦ ⟨?_, fun kk ↦ ?_⟩⟩
  · rw [Real.norm_eq_abs]
    obtain ⟨h0, h1⟩ := h01 (gam * (t - t1))
    calc |c * (1 - eta (gam * (t - t1))) - c₂ * eta2 (X * (t - t0))|
        ≤ |c * (1 - eta (gam * (t - t1)))| + |c₂ * eta2 (X * (t - t0))| := abs_sub _ _
      _ = |c| * |1 - eta (gam * (t - t1))| + |c₂| * |eta2 (X * (t - t0))| := by norm_num
      _ ≤ A₁ * 1 + A₂ * H2 := by
          refine add_le_add (mul_le_mul hc ?_ (abs_nonneg _) hA₁)
            (mul_le_mul hc₂ (hH2 _) (abs_nonneg _) hA₂)
          rw [abs_le]
          constructor <;> linarith
      _ = A₁ + A₂ * H2 := by ring
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc huv)
      (hsm.contDiffAt.of_le (by exact_mod_cast le_top)) ht,
      iteratedDeriv_Z eta eta2 heta heta2 c c₂ gam X t1 t0 kk t, Real.norm_eq_abs]
    have hgk : gam ^ kk ≤ X ^ kk := pow_le_pow_left₀ hgam.le hX kk
    have hramp : |(if kk = 0 then c else 0) -
        c * (gam ^ kk * iteratedDeriv kk eta (gam * (t - t1)))| ≤
        A₁ * etaN kk * X ^ kk := by
      by_cases hk : kk = 0
      · subst hk
        rw [ite_eq_left rfl, pow_zero, pow_zero, one_mul, mul_one, iteratedDeriv_zero]
        obtain ⟨h0, h1⟩ := h01 (gam * (t - t1))
        have : |c - c * eta (gam * (t - t1))| = |c| * |1 - eta (gam * (t - t1))| := by
          rw [← abs_mul]; ring_nf
        rw [this]
        refine mul_le_mul hc ?_ (abs_nonneg _) hA₁
        rw [abs_le]
        constructor <;> linarith
      · rw [ite_eq_right hk, zero_sub, abs_neg, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg hgam.le kk)]
        have h := hetaN kk (gam * (t - t1))
        rw [Real.norm_eq_abs] at h
        calc |c| * (gam ^ kk * |iteratedDeriv kk eta (gam * (t - t1))|)
            ≤ A₁ * (X ^ kk * etaN kk) :=
              mul_le_mul hc (mul_le_mul hgk h (abs_nonneg _) (pow_nonneg hX0 kk))
                (by positivity) hA₁
          _ = A₁ * etaN kk * X ^ kk := by ring
    have hdip : |c₂ * (X ^ kk * iteratedDeriv kk eta2 (X * (t - t0)))| ≤
        A₂ * eta2N kk * X ^ kk := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hX0 kk)]
      have h := heta2N kk (X * (t - t0))
      rw [Real.norm_eq_abs] at h
      calc |c₂| * (X ^ kk * |iteratedDeriv kk eta2 (X * (t - t0))|) ≤ A₂ * (X ^ kk * eta2N kk) :=
            mul_le_mul hc₂ (mul_le_mul_of_nonneg_left h (pow_nonneg hX0 kk)) (by positivity) hA₂
        _ = A₂ * eta2N kk * X ^ kk := by ring
    calc |(if kk = 0 then c else 0) - c * (gam ^ kk * iteratedDeriv kk eta (gam * (t - t1))) -
            c₂ * (X ^ kk * iteratedDeriv kk eta2 (X * (t - t0)))|
        ≤ |(if kk = 0 then c else 0) - c * (gam ^ kk * iteratedDeriv kk eta (gam * (t - t1)))| +
            |c₂ * (X ^ kk * iteratedDeriv kk eta2 (X * (t - t0)))| := abs_sub _ _
      _ ≤ A₁ * etaN kk * X ^ kk + A₂ * eta2N kk * X ^ kk := add_le_add hramp hdip
      _ = (A₁ * etaN kk + A₂ * eta2N kk) * X ^ kk := by ring

/-- For `l ≥ 2`: `ϖ_l = L_l s̃_l` and `λ_max = c_Λ L_l sin s̃_l`. -/
private theorem letters_ge_two (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (l : ℕ) (hl : 2 ≤ l) :
    S.varpi P N1 k l = logGain P N1 k l * S.sTilt P N1 k l ∧
    S.lamMax P N1 k l = P.cLam * logGain P N1 k l * Real.sin (S.sTilt P N1 k l) ∧
    SkeletonReadout.Lam P N1 k l = logGain P N1 k l := by
  have hl1 : ¬ l ≤ 1 := by omega
  simp only [SkeletonReadout.varpi, tiltAmplitude, SkeletonReadout.lamMax, steerRange,
    SkeletonReadout.Lam, steerRate, SkeletonReadout.sTilt, ite_eq_right hl1, and_self]

/-- For the first stage: `ϖ₁ = c_Λ Λ₁ s_*` and `λ_max = c_Λ Λ₁ sin s_*`. -/
private theorem letters_one (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) :
    S.varpi P N1 k 1 = P.cLam * P.Lambda1 * P.sStar ∧
    S.lamMax P N1 k 1 = P.cLam * P.Lambda1 * Real.sin P.sStar ∧
    SkeletonReadout.Lam P N1 k 1 = P.Lambda1 := by
  simp only [SkeletonReadout.varpi, tiltAmplitude, SkeletonReadout.lamMax, steerRange,
    SkeletonReadout.Lam, steerRate, ite_eq_left (le_refl 1), and_self]

/-- If `v = r ê(φ)` then `v₀ = r sin φ`. -/
private theorem polar_fst (v : R2) (r φ : ℝ) (h : v = r • Mat2.unitAt φ) :
    v 0 = r * Real.sin φ := by
  rw [h, PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord φ).1]

open StageAnalysis in
/-- The steer part of Z6 for every stage. -/
private theorem steer (W : StageWindows) (P : DesignParams) (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (hS : ReadoutFacts W P ε N1 k S)
    (hzhi : 0 ≤ W.zetaHi) (hCphi : 0 ≤ W.Cphi) (hCvth : 0 < W.Cvth) (hcLam : 1 ≤ P.cLam)
    (hH2 : 0 ≤ P.H2) (hΛ1 : 1 ≤ P.Lambda1) (hsStar : 0 ≤ P.sStar)
    (heta : ContDiff ℝ ∞ P.eta) (heta2 : ContDiff ℝ ∞ P.eta2)
    (h01 : ∀ x : ℝ, 0 ≤ P.eta x ∧ P.eta x ≤ 1) (hone : P.eta 1 = 1)
    (hetaN : ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n P.eta x‖ ≤ B.etaN n)
    (heta2N : ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n P.eta2 x‖ ≤ B.eta2N n)
    (hH2b : ∀ x : ℝ, |P.eta2 x| ≤ P.H2) (hN0 : ∀ n : ℕ, 0 ≤ B.etaN n ∧ 0 ≤ B.eta2N n)
    (hLam : ∀ l : ℕ, 2 ≤ l → 1 ≤ SkeletonReadout.Lam P N1 k l) :
    SizesZ6Steer W P B N1 k S := by
  intro l hl
  have h1B : S.tOne l < S.tB l := hS.tOne_lt_tB hl
  have ht1I : S.tOne l ∈ S.Iwin l :=
    ⟨((hS.tIn_lt_tA hl).trans (hS.tA_lt_tOne hl)).le, h1B.trans (hS.tB_lt_Tstar hl)⟩
  have ht1S : S.tOne l ∈ S.Swin l := ⟨le_rfl, h1B.le⟩
  have hΓ : 0 < S.Gam P N1 k l := hS.Gam_pos hl
  obtain ⟨hpol, -⟩ := hS.zeta_polar hl ht1I
  have hnz : ‖S.zeta l (S.tOne l)‖ ≤ W.zetaHi := (hS.zeta_window hl ht1I).2
  have hfst : (S.zeta l (S.tOne l)) 0 = ‖S.zeta l (S.tOne l)‖ * Real.sin (S.phi l (S.tOne l)) :=
    polar_fst _ _ _ hpol
  have habs_fst : |(S.zeta l (S.tOne l)) 0| ≤ W.zetaHi * |S.phi l (S.tOne l)| := by
    rw [hfst, abs_mul, abs_norm]
    exact mul_le_mul hnz Real.abs_sin_le_abs (abs_nonneg _) hzhi
  obtain ⟨hsteer, -, -, -, hlamr, -⟩ := hS.plus l hl
  obtain ⟨h2φ, h1φ, -⟩ := hsteer _ ht1S
  obtain ⟨hlam0, hlamM⟩ := hlamr
  have hcoef : |S.phi l (S.tOne l)| ≤ (W.Cphi + 6 / 5 * P.H2) * S.varpi P N1 k l ∧
      S.lamMax P N1 k l ≤ P.cLam * S.varpi P N1 k l ∧ 0 ≤ S.varpi P N1 k l ∧
      1 ≤ SkeletonReadout.Lam P N1 k l := by
    rcases Nat.lt_or_ge l 2 with hl1 | hl2
    · have hleq : l = 1 := by omega
      subst hleq
      obtain ⟨hv, hm, hL⟩ := letters_one S P N1 k
      rw [hv, hm, hL]
      have hφ := (h1φ rfl).1
      have hsin : Real.sin P.sStar ≤ P.sStar := Real.sin_le hsStar
      have hz : P.zPlus = P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar := rfl
      have hcΛ : 0 ≤ P.cLam * P.Lambda1 := by nlinarith
      refine ⟨hφ.trans ?_, ?_, by positivity, hΛ1⟩
      · rw [hz]
        have h1 : P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar ≤
            P.cLam * P.Lambda1 * P.H2 * P.sStar :=
          mul_le_mul_of_nonneg_left hsin (mul_nonneg hcΛ hH2)
        nlinarith [mul_nonneg hCphi (mul_nonneg hcΛ hsStar)]
      · have h1 : P.cLam * P.Lambda1 * Real.sin P.sStar ≤ P.cLam * P.Lambda1 * P.sStar :=
          mul_le_mul_of_nonneg_left hsin hcΛ
        nlinarith [mul_nonneg hcΛ hsStar]
    · obtain ⟨hv, hm, hL⟩ := letters_ge_two S P N1 k l hl2
      have hφ := (h2φ hl2).1
      obtain ⟨_, hϑhi⟩ := hS.vartheta_window hl2 ht1I
      have hϑpos : 0 < S.vartheta l (S.tOne l) := (hS.e.2.1 l hl2 _ ht1I).2.2.2.2.1
      have hs0 : 0 ≤ S.sTilt P N1 k l := by
        by_contra hneg
        push Not at hneg
        nlinarith
      have hL1 : 1 ≤ logGain P N1 k l := by rw [← hL]; exact hLam l hl2
      have hL0 : 0 ≤ logGain P N1 k l := by linarith
      have hvarpi0 : 0 ≤ S.varpi P N1 k l := by rw [hv]; exact mul_nonneg hL0 hs0
      refine ⟨hφ.trans ?_, ?_, hvarpi0, hLam l hl2⟩
      · nlinarith [mul_nonneg hH2 hvarpi0]
      · rw [hm, hv]
        have hsin : Real.sin (S.sTilt P N1 k l) ≤ S.sTilt P N1 k l := Real.sin_le hs0
        have := mul_le_mul_of_nonneg_left hsin (mul_nonneg (by linarith : (0 : ℝ) ≤ P.cLam) hL0)
        nlinarith
  obtain ⟨hφb, hlamMax, hvarpi0, hΛ⟩ := hcoef
  set A₁ := W.zetaHi * ((W.Cphi + 6 / 5 * P.H2) * S.varpi P N1 k l) with hA₁
  set A₂ := W.zetaHi * (P.cLam * S.varpi P N1 k l) with hA₂
  have hc : |(S.zeta l (S.tOne l)) 0| ≤ A₁ :=
    habs_fst.trans (mul_le_mul_of_nonneg_left hφb hzhi)
  have hc₂ : |S.lam l * ‖S.zeta l (S.tOne l)‖| ≤ A₂ := by
    rw [abs_mul, abs_norm, abs_of_nonneg hlam0, mul_comm]
    exact mul_le_mul hnz (hlamM.trans hlamMax) hlam0 hzhi
  have hX : S.Gam P N1 k l ≤ SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l :=
    le_mul_of_one_le_left hΓ.le hΛ
  have hone' : 1 ≤ B.etaN 0 := by
    have h := hetaN 0 1
    rw [iteratedDeriv_zero, hone, norm_one] at h
    exact h
  obtain ⟨hsm, hbd⟩ := profile_bounds P.eta P.eta2 heta heta2 B.etaN B.eta2N P.H2
    h01 hone' hetaN heta2N hH2b ((S.zeta l (S.tOne l)) 0) (S.lam l * ‖S.zeta l (S.tOne l)‖)
    (S.Gam P N1 k l) (SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l) (S.tOne l)
    (S.tOne l + (S.Gam P N1 k l)⁻¹) A₁ A₂ (S.tOne l) (S.tB l) h1B hc hc₂ hΓ hX
  rw [Zsteer_eq]
  refine ⟨hsm, fun t ht ↦ ⟨((hbd t ht).1).trans ?_, fun kk ↦ ((hbd t ht).2 kk).trans ?_⟩⟩
  · rw [hA₁, hA₂]
    nlinarith [mul_nonneg hzhi (mul_nonneg hH2 hvarpi0)]
  · change (A₁ * B.etaN kk + A₂ * B.eta2N kk) *
        (SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l) ^ kk ≤
      W.zetaHi * ((W.Cphi + 6 / 5 * P.H2) * B.etaN kk + (P.cLam + 1) * B.eta2N kk) *
        S.varpi P N1 k l * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l ^ kk
    unfold rateX
    have hXk : 0 ≤ (SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l) ^ kk :=
      pow_nonneg (hΓ.le.trans hX) kk
    rw [hA₁, hA₂]
    have hextra : 0 ≤ W.zetaHi * B.eta2N kk * S.varpi P N1 k l *
        (SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l) ^ kk :=
      mul_nonneg (mul_nonneg (mul_nonneg hzhi (hN0 kk).2) hvarpi0) hXk
    nlinarith [hextra]

end SizesZ6Closed

open TimeRegularity.SizesZ6Closed in
/-- Z6 at every stage for every readout in standing, once `N₁` is past the threshold of the
schedule facts. -/
theorem SizesZ6Closed.proof : SizesZ6Closed := by
  intro W P B ε hW hP hC hB
  by_cases hε : 0 < ε ∧ ε ≤ 1 / 2
  swap
  · refine ⟨0, fun N1 _ k S h l _ ↦ absurd ?_ hε⟩
    exact ⟨h.eps_pos, (h.eps_le.trans ((min_le_left _ _).trans (min_le_left _ _))).trans
      (by norm_num)⟩
  obtain ⟨Ns, hNs⟩ := ScheduleFactsClosed.proof W hW P hP ε hε.1 hε.2
  refine ⟨Ns, fun N1 hN1 k S h l hl ↦ ?_⟩
  have hS : ReadoutFacts W P ε N1 k S := h.facts
  have hσ : ∀ j : ℕ, 0 < S.sigma j := hS.d.2.2.2.2.2
  obtain ⟨_, hcI⟩ := hS.c l hl
  obtain ⟨_, hGBl, hWwin, _⟩ := hS.plus l hl
  have key : ∀ t ∈ S.Iwin l,
      ‖S.Theta l t‖ = S.Pamp l t ∧ 0 < N P N1 l ∧ 0 < S.Pamp l t := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, hΘ, hΘN, _⟩ := hcI t ht
    refine ⟨?_, N_pos hΘ hΘN, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_neg hΘ]
      rfl
    · change 0 < -S.Theta l t
      linarith
  have hSF : ScheduleFacts W P ε N1 k S.sigma := hNs N1 hN1 k h.kAdmissible S.sigma
  have hLam : ∀ l' : ℕ, 2 ≤ l' → 1 ≤ SkeletonReadout.Lam P N1 k l' := by
    intro l' hl'
    obtain ⟨-, -, -, -, hS5, -⟩ :=
      hSF l' (TimeRegularity.SizesZ7Closed.clockLaw W P ε N1 S hS.d (l' - 1))
    obtain ⟨_, hL1, -⟩ := hS5.1 l' (by omega) le_rfl
    rw [(letters_ge_two S P N1 k l' hl').2.2]
    nlinarith [hε.1, hε.2]
  have hcLam : 1 ≤ P.cLam := by linarith [hC.vbar_lt_cLam, hW.vbar_gt]
  have hH2 : 0 ≤ P.H2 := by linarith [hP.one_le_H2]
  have hzhi : 0 ≤ W.zetaHi := by linarith [hW.zetaHi_gt]
  have hCphi : 0 ≤ W.Cphi := by
    have := mul_nonneg hP.cLam_pos.le hH2
    linarith [hC.Cphi_gt]
  have hCvth : 0 < W.Cvth := by linarith [hW.Cvth_gt]
  have hΛ1 : 1 ≤ P.Lambda1 := by nlinarith [hC.Lambda1_ge, hP.one_le_H2, hcLam]
  have h01 : ∀ x : ℝ, 0 ≤ P.eta x ∧ P.eta x ≤ 1 := by
    intro x
    constructor
    · rcases le_or_gt x 0 with hx | hx
      · rw [hP.eta_zero x hx]
      · rw [← hP.eta_zero 0 le_rfl]
        exact hP.eta_mono hx.le
    · rcases le_or_gt 1 x with hx | hx
      · rw [hP.eta_one x hx]
      · rw [← hP.eta_one 1 le_rfl]
        exact hP.eta_mono hx.le
  have hN0 : ∀ n : ℕ, 0 ≤ B.etaN n ∧ 0 ≤ B.eta2N n := fun n ↦
    ⟨(hB.2.2.2.2.2.2.2.2.2.2.2.2 n).1, (hB.2.2.2.2.2.2.2.2.2.2.2.2 n).2.1⟩
  have hsteer : SizesZ6Steer W P B N1 k S :=
    steer W P B ε N1 k S hS hzhi hCphi hCvth hcLam hH2 hΛ1 hP.sStar_pos.le
      hP.eta_smooth hP.eta2_smooth h01 (hP.eta_one 1 le_rfl) hB.1 hB.2.1 hP.eta2_bound hN0 hLam
  refine ⟨?_, ?_, hsteer⟩
  · intro t ht
    have htI := Wwin_subset hS.b hl ht
    obtain ⟨hΘ, hN, _⟩ := key t htI
    have hhat : ‖S.OmegaHat P N1 l t‖ ≤ W.COmHat * S.Pamp l t :=
      hat_le (hσ (l - 1)) hN (hWwin t ht)
    refine ⟨norm_Ytop S P N1 l t, ?_, hhat⟩
    rw [hΘ]
    linarith
  · intro t ht
    have htI := GBl_subset hS.b hl ht
    obtain ⟨_, hN, _⟩ := key t htI
    exact hat_le (hσ (l - 1)) hN (hGBl t ht)

end AffineCore.TimeRegularity
