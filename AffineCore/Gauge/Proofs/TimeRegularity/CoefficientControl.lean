/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

import AffineCore.Gauge.Statement.TimeRegularity.Main
import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Gauge.Framework.Ladder.Profile
import AffineCore.Gauge.Framework.Ladder.PiControl
import AffineCore.Gauge.Framework.Ladder.PiReadout
import AffineCore.Gauge.Construction.TimeRegularity.CovectorControl
import AffineCore.Framework.ODE.Propagator
import AffineCore.Gauge.Proofs.TimeRegularity.ClockSums
import AffineCore.Gauge.Proofs.TimeRegularity.CovectorLengthSizes
public import AffineCore.Gauge.Proofs.TimeRegularity.StrainFrameControl
import CAS.CEGA
import BoussinesqBlowup.Hypotheses

/-!
# Theorem A, part A2: the remaining skeleton quantities

Part A2 of Theorem A at a stage `m`: the stirring rate, the directions of all layers `i ≤ m` and
their perpendiculars, the ramp, `|ζ_m|²`, `ζ_m 0`, `Θ_m`, `Ω̂_m`, `Bamp`, the gradient below, the
coefficients `â`, `b̂` and several products of flow maps are `Π_m`-controlled with the stated sizes
(`CoefficientControl.proof`). The input is the items of Proposition 4.20 at stage `m`, and the
constants are `StrainFrame.budgetConstA2 W A C'`. Each quantity is either an item directly, a
transfer of an item bound in `unitTwo` to the gauge, or a product and composition of controlled
quantities (`TimeRegularity.CoefficientControl.of_relations`).
-/

public section

noncomputable section
open Set
open scoped ContDiff
open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

open BoussinesqBlowup Ladders

namespace CoefficientControl

/-- A smooth function with `|f| ≤ C_0 S` and `|f^(k)| ≤ C_k P^k S` for `1 ≤ k ≤ n` is `P`-controlled
to order `n` with size `S`. -/
private theorem pi_of_bounds {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S P : ℝ} (hs : ContDiffOn ℝ ∞ f (Ico t₁ T))
    (h0 : ∀ t ∈ Ico t₁ T, ‖f t‖ ≤ C 0 * S)
    (hk : ∀ k, 1 ≤ k → k ≤ n →
      ∀ t ∈ Ico t₁ T, ‖iteratedDerivWithin k f (Ico t₁ T) t‖ ≤ C k * P ^ k * S) :
    IsPiControlled C n t₁ T f S P := by
  refine ⟨hs, fun k hkn t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    simpa [iteratedDerivWithin_zero] using h0 t ht
  · exact hk k hkpos hkn t ht

/-- From item 1: the stirring rate `ψ'` is `Π_m`-controlled. -/
private theorem psidot (A : Letters) (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout)
    (C' C : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hPi1 : Pi1 A C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.psi m)
    (hFact_psi : ContDiffOn ℝ ∞ S.psi (Ico (S.tIn m) S.Tstar))
    (hFact_psi' : ∀ t ∈ Ico (S.tIn m) S.Tstar,
      HasDerivWithinAt S.psi (S.psidot t) (Ico (S.tIn m) S.Tstar) t)
    (hFact_psidot : ∀ t ∈ Ico (S.tIn m) S.Tstar, |S.psidot t| ≤ P.Cpsi)
    (hSched_Cpsi : P.Cpsi ≤ gaugePi P N1 m) (hLet_gaugePi : 1 ≤ gaugePi P N1 m)
    (hC0 : 1 ≤ C 0)
    (hC_A2_psidot : ∀ b : ℕ, 1 ≤ b → b ≤ Q P m - 1 → C' (b + 1) * A.cQ ^ (b + 1) ≤ C b) :
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar S.psidot (gaugePi P N1 m) (gaugePi P N1 m) := by
  have hPi0 : 0 ≤ gaugePi P N1 m := zero_le_one.trans hLet_gaugePi
  have hQ : Q P m - 1 + 1 = Q P m :=
    Nat.sub_add_cancel (Skeleton.StageAux.ScheduleAux.one_le_Q P m hm)
  have hshift : IsPiControlled (fun b ↦ C' (b + 1) * A.cQ ^ (b + 1)) (Q P m - 1) (S.tIn m) S.Tstar
      S.psidot (gaugePi P N1 m) (gaugePi P N1 m) := by
    refine IsPiControlled.piOfDerivShift (C := fun b ↦ C' b * A.cQ ^ b) hFact_psi hFact_psi' ?_
    intro b hb1 hb t ht
    rw [hQ] at hb
    exact hPi1 b hb1 hb t ht
  refine StrainFrame.piRepack hshift (fun t ht ↦ ?_) hC_A2_psidot hPi0 hPi0
  rw [Real.norm_eq_abs]
  have h := hFact_psidot t ht
  nlinarith [hSched_Cpsi, hC0, hPi0]

/-- From item 3: the directions of the layers and their perpendiculars are `Π_m`-controlled with
size `1`. -/
private theorem ehat (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (C' C : ℕ → ℝ) (m : ℕ)
    (hPi3 : Pi3 C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.ehat (fun i t ↦ Mat2.perp (S.ehat i t))
      S.tilt m)
    (hLet_gaugePi : 1 ≤ gaugePi P N1 m) (hC0 : 1 ≤ C 0)
    (hC_A2_ehat : ∀ b : ℕ, 1 ≤ b → b ≤ Q P m → C' b ≤ C b) :
    ∀ i : ℕ, i ≤ m →
      IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.ehat i) 1 (gaugePi P N1 m) ∧
        IsPiControlled C (Q P m) (S.tIn m) S.Tstar (fun t ↦ Mat2.perp (S.ehat i t)) 1
          (gaugePi P N1 m) := by
  intro i hi
  have hPi0 : 0 ≤ gaugePi P N1 m := zero_le_one.trans hLet_gaugePi
  obtain ⟨h1, h2, -, -⟩ := hPi3 i hi
  refine ⟨StrainFrame.piRepack h1 (fun t _ ↦ ?_) hC_A2_ehat zero_le_one hPi0,
    StrainFrame.piRepack h2 (fun t _ ↦ ?_) hC_A2_ehat zero_le_one hPi0⟩
  · rw [PiControlAux.ehat_norm, mul_one]
    exact hC0
  · rw [Mat2.norm_perp_eq, PiControlAux.ehat_norm, mul_one]
    exact hC0

/-- The ramp of stage `m` is `Π_m`-controlled, from the derivative bounds of the smooth step. -/
private theorem ramp (P : DesignParams) (B : ProfileBounds) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m)
    (hFact_eta : ContDiff ℝ ∞ P.eta)
    (hB_eta : ∀ (n : ℕ) (t : ℝ), ‖iteratedDeriv n P.eta t‖ ≤ B.etaN n)
    (hSched_Gam_nonneg : 0 ≤ S.Gam P N1 k m) (hSched_Gam : S.Gam P N1 k m ≤ gaugePi P N1 m) :
    ContDiffOn ℝ ∞ (S.ramp P N1 k m) (Ico (S.tIn m) S.Tstar) ∧
      ∀ b : ℕ, b ≤ Q P m → ∀ t ∈ Ico (S.tIn m) S.Tstar,
        ‖iteratedDerivWithin b (S.ramp P N1 k m) (Ico (S.tIn m) S.Tstar) t‖ ≤
          gaugePi P N1 m ^ b * B.etaN b := by
  have hm0 : m ≠ 0 := by omega
  have hramp : S.ramp P N1 k m = fun t ↦ P.eta (S.Gam P N1 k m * (t - S.tIn m)) := by
    funext t
    simp [SkeletonReadout.ramp, hm0]
  have hsmooth : ContDiff ℝ ∞ (S.ramp P N1 k m) := by
    rw [hramp]
    exact hFact_eta.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)))
  refine ⟨hsmooth.contDiffOn, fun b _ t ht ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico _ _)
    (hsmooth.contDiffAt.of_le (by exact_mod_cast le_top)) ht, hramp,
    iteratedDeriv_profile P.eta hFact_eta _ _ b t, norm_mul, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg hSched_Gam_nonneg]
  exact mul_le_mul (pow_le_pow_left₀ hSched_Gam_nonneg hSched_Gam b) (hB_eta b _) (norm_nonneg _)
    (pow_nonneg (hSched_Gam_nonneg.trans hSched_Gam) b)

/-- A bound `|f^(b)| ≤ C'_b θ unitTwo` transfers to `Π_m`-control with size `θ`. -/
private theorem pi_of_transfer (A : Letters) {C' C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {f : ℝ → ℝ}
    {θ Pg : ℝ} (hs : ContDiffOn ℝ ∞ f (Ico t₁ T)) (h0 : ∀ t ∈ Ico t₁ T, ‖f t‖ ≤ θ)
    (hk : ∀ b : ℕ, 1 ≤ b → b ≤ n → ∀ t ∈ Ico t₁ T,
      ‖iteratedDerivWithin b f (Ico t₁ T) t‖ ≤ C' b * θ * ((A.cUnit + A.cQ ^ b) * Pg ^ b))
    (hPg : 0 ≤ Pg) (hC0 : 1 ≤ C 0)
    (hC : ∀ b : ℕ, 1 ≤ b → b ≤ n → C' b * (A.cUnit + A.cQ ^ b) ≤ C b) :
    IsPiControlled C n t₁ T f θ Pg := by
  refine pi_of_bounds hs (fun t ht ↦ ?_) (fun b hb1 hb t ht ↦ ?_)
  · have h := h0 t ht
    have hθ : 0 ≤ θ := (norm_nonneg _).trans h
    nlinarith [h, hθ, hC0]
  · have hθ : 0 ≤ θ := (norm_nonneg _).trans (h0 t ht)
    calc ‖iteratedDerivWithin b f (Ico t₁ T) t‖
        ≤ C' b * θ * ((A.cUnit + A.cQ ^ b) * Pg ^ b) := hk b hb1 hb t ht
      _ = (C' b * (A.cUnit + A.cQ ^ b)) * Pg ^ b * θ := by ring
      _ ≤ C b * Pg ^ b * θ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC b hb1 hb) (pow_nonneg hPg _)) hθ

/-- From item 7: `Θ_m` is `Π_m`-controlled with size `θ*_m`. -/
private theorem Theta (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (S : SkeletonReadout) (C' C : ℕ → ℝ) (m : ℕ)
    (hPi7 : Pi7 A C' (Q P) (gaugePi P N1) S.tIn (thetaStar P N1 W.CTheta) S.Tstar S.Theta m)
    (hFact_ThetaSmooth : ContDiffOn ℝ ∞ (S.Theta m) (Ico (S.tIn m) S.Tstar))
    (hLet_gaugePi : 1 ≤ gaugePi P N1 m) (hC0 : 1 ≤ C 0)
    (hC_A2_theta : ∀ b : ℕ, 1 ≤ b → b ≤ Q P m → C' b * (A.cUnit + A.cQ ^ b) ≤ C b) :
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.Theta m) (thetaStar P N1 W.CTheta m)
      (gaugePi P N1 m) :=
  pi_of_transfer A hFact_ThetaSmooth hPi7.1 (fun b hb1 hb t ht ↦ by
      have h := hPi7.2 b hb1 hb t ht
      unfold unitTwo at h
      exact h)
    (zero_le_one.trans hLet_gaugePi) hC0 hC_A2_theta

/-- From item 8: `Ω̂_m` is `Π_m`-controlled with size `θ*_m`. -/
private theorem OmegaHat (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (S : SkeletonReadout) (C' C : ℕ → ℝ) (m : ℕ)
    (hPi8 : Pi8 A C' (Q P) (gaugePi P N1) S.tIn (thetaStar P N1 W.CTheta) S.Tstar
      (S.OmegaHat P N1) m)
    (hFact_OmegaHatSmooth : ContDiffOn ℝ ∞ (S.OmegaHat P N1 m) (Ico (S.tIn m) S.Tstar))
    (hLet_gaugePi : 1 ≤ gaugePi P N1 m) (hC0 : 1 ≤ C 0)
    (hC_A2_omegaHat : ∀ b : ℕ, 1 ≤ b → b ≤ Q P m → C' b * (A.cUnit + A.cQ ^ b) ≤ C b) :
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.OmegaHat P N1 m) (thetaStar P N1 W.CTheta m)
      (gaugePi P N1 m) :=
  pi_of_transfer A hFact_OmegaHatSmooth hPi8.1 (fun b hb1 hb t ht ↦ by
      have h := hPi8.2 b hb1 hb t ht
      unfold unitTwo at h
      exact h)
    (zero_le_one.trans hLet_gaugePi) hC0 hC_A2_omegaHat

/-- The sized version of `pi_of_bounds`, with separate constants for the size and the
derivatives. -/
private theorem pi_of_bounds_sized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t₁ T P S₀ Sz : ℝ} {n : ℕ} {D CA : ℕ → ℝ} (hP : 0 ≤ P)
    (hs : ContDiffOn ℝ ∞ f (Ico t₁ T)) (h0 : ∀ t ∈ Ico t₁ T, ‖f t‖ ≤ S₀)
    (hk : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ∀ t ∈ Ico t₁ T, ‖iteratedDerivWithin j f (Ico t₁ T) t‖ ≤ D j * P ^ j)
    (h0' : S₀ ≤ CA 0 * Sz) (hk' : ∀ j : ℕ, 1 ≤ j → j ≤ n → D j ≤ CA j * Sz) :
    IsPiControlled CA n t₁ T f Sz P := by
  refine ⟨hs, fun j hj t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with hz | hpos
  · subst hz
    rw [iteratedDerivWithin_zero, pow_zero, mul_one]
    exact (h0 t ht).trans h0'
  · calc ‖iteratedDerivWithin j f (Ico t₁ T) t‖ ≤ D j * P ^ j := hk j hpos hj t ht
      _ ≤ CA j * Sz * P ^ j := mul_le_mul_of_nonneg_right (hk' j hpos hj) (pow_nonneg hP j)
      _ = CA j * P ^ j * Sz := by ring

/-- The gradient below is at most `A₀ + ∑_{j < m} (1 + ε) σ_j²` when the amplitudes satisfy row Z8.
-/
private theorem norm_Gbelow_le (P : DesignParams) (N1 ε : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (t : ℝ)
    (hA : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → 0 ≤ S.Aamp P N1 j t ∧
      S.Aamp P N1 j t ≤ (1 + ε) * S.sigma j ^ 2)
    (hramp : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → S.ramp P N1 k j t = 1)
    (hFact_A0 : P.A0 = S.sigma 0 ^ 2) (hLet_eps : 0 ≤ ε) :
    ‖S.Gbelow P N1 k m t‖ ≤ (1 + ε) * ∑ j ∈ Finset.range m, S.sigma j ^ 2 := by
  unfold SkeletonReadout.Gbelow
  rw [norm_neg, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
  rw [norm_smul, PiControlAux.ehat_norm, mul_one, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos j with hz | hpos
  · subst hz
    unfold SkeletonReadout.ramp SkeletonReadout.Aamp
    rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, hFact_A0, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · obtain ⟨h0, h1⟩ := hA j hpos hjm
    rw [hramp j hpos hjm, one_mul, abs_of_nonneg h0]
    exact h1

/-- The gradient below is `Π_m`-controlled with raw constants, from items 3 and 5. -/
private theorem Gbelow_raw (W : StageWindows) (A : Letters) (P : DesignParams) (ε N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C' : ℕ → ℝ) (m : ℕ)
    (hPi3 : Pi3 C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.ehat (fun i t ↦ Mat2.perp (S.ehat i t))
      S.tilt m)
    (hPi5 : Pi5 W A ε C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar (S.Aamp P N1) m)
    (hFact_A_nonneg : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar,
      0 ≤ S.Aamp P N1 j t)
    (hFact_ramp : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar,
      S.ramp P N1 k j t = 1)
    (hFact_AampSmooth : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
      ContDiffOn ℝ ∞ (S.Aamp P N1 j) (Ico (S.tIn m) S.Tstar))
    (hFact_A0 : P.A0 = S.sigma 0 ^ 2)
    (hLet_eps : 0 ≤ ε) (hLet_cU : 0 ≤ A.cUnit) (hLet_cQ : 0 ≤ A.cQ) (hC'0 : ∀ i : ℕ, 0 ≤ C' i)
    (hSched_Pi : 0 ≤ gaugePi P N1 m)
    (hSched_sigmaSqSum : (1 + ε) * ∑ j ∈ Finset.range m, S.sigma j ^ 2 ≤
      cGbelow * S.sigma (m - 1) ^ 2) :
    IsPiControlled (convSeq (fun i ↦ 1 + C' i * (A.cUnit + A.cQ ^ i)) C') (Q P m) (S.tIn m) S.Tstar
      (S.Gbelow P N1 k m)
      (cGbelow * S.sigma (m - 1) ^ 2) (gaugePi P N1 m) := by
  set Pm := gaugePi P N1 m
  set CA : ℕ → ℝ := fun i ↦ 1 + C' i * (A.cUnit + A.cQ ^ i) with hCA
  have hCA0 : ∀ i, 1 ≤ CA i := fun i ↦ by
    have : 0 ≤ C' i * (A.cUnit + A.cQ ^ i) :=
      mul_nonneg (hC'0 i) (add_nonneg hLet_cU (pow_nonneg hLet_cQ i))
    simp only [hCA]
    linarith
  have hCAnn : ∀ i, 0 ≤ CA i := fun i ↦ zero_le_one.trans (hCA0 i)
  have h1ε : 1 ≤ 1 + ε := by linarith
  have hA : ∀ j ∈ Finset.range m,
      IsPiControlled CA (Q P m) (S.tIn m) S.Tstar (S.Aamp P N1 j) ((1 + ε) * S.sigma j ^ 2) Pm := by
    intro j hj
    have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
    rcases Nat.eq_zero_or_pos j with hz | hpos
    · subst hz
      have hconst : S.Aamp P N1 0 = fun _ ↦ P.A0 := by rfl
      rw [hconst]
      refine ⟨contDiffOn_const, fun i hi t _ ↦ ?_⟩
      rw [iteratedDerivWithin_const]
      split_ifs with h
      · subst h
        rw [Real.norm_eq_abs, hFact_A0, abs_of_nonneg (sq_nonneg _), pow_zero, mul_one]
        have hσ : 0 ≤ S.sigma 0 ^ 2 := sq_nonneg _
        calc S.sigma 0 ^ 2 = 1 * (1 * S.sigma 0 ^ 2) := by ring
          _ ≤ CA 0 * ((1 + ε) * S.sigma 0 ^ 2) :=
            mul_le_mul (hCA0 0) (mul_le_mul_of_nonneg_right h1ε hσ) (by positivity) (hCAnn 0)
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg (hCAnn i) (pow_nonneg hSched_Pi i))
          (mul_nonneg (zero_le_one.trans h1ε) (sq_nonneg _))
    · obtain ⟨hA0, hAk⟩ := hPi5 j hpos hjm
      have hσ : 0 ≤ S.sigma j ^ 2 := sq_nonneg _
      refine pi_of_bounds_sized (S₀ := (1 + ε) * S.sigma j ^ 2)
        (D := fun i ↦ C' i * S.sigma j ^ 2 * (A.cUnit + A.cQ ^ i)) hSched_Pi
        (hFact_AampSmooth j hpos hjm) (fun t ht ↦ ?_) (fun i hi hin t ht ↦ ?_) ?_ (fun i _ _ ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (hFact_A_nonneg j hpos hjm t ht)]
        exact hA0 t ht
      · have h := (hAk i hi hin).2.2 t ht |>.2
        unfold unitTwo at h
        calc ‖iteratedDerivWithin i (S.Aamp P N1 j) (Ico (S.tIn m) S.Tstar) t‖
            ≤ C' i * S.sigma j ^ 2 * ((A.cUnit + A.cQ ^ i) * Pm ^ i) := h
          _ = C' i * S.sigma j ^ 2 * (A.cUnit + A.cQ ^ i) * Pm ^ i := by ring
      · calc (1 + ε) * S.sigma j ^ 2 = 1 * ((1 + ε) * S.sigma j ^ 2) := by ring
          _ ≤ CA 0 * ((1 + ε) * S.sigma j ^ 2) :=
            mul_le_mul_of_nonneg_right (hCA0 0) (mul_nonneg (zero_le_one.trans h1ε) hσ)
      · calc C' i * S.sigma j ^ 2 * (A.cUnit + A.cQ ^ i)
            = C' i * (A.cUnit + A.cQ ^ i) * (1 * S.sigma j ^ 2) := by ring
          _ ≤ CA i * ((1 + ε) * S.sigma j ^ 2) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right h1ε hσ) (by positivity) (hCAnn i)
            simp only [hCA]
            linarith
  have hterm : ∀ j ∈ Finset.range m,
      IsPiControlled (convSeq CA C') (Q P m) (S.tIn m) S.Tstar
        (fun t ↦ (S.ramp P N1 k j t * S.Aamp P N1 j t) • S.ehat j t)
        ((1 + ε) * S.sigma j ^ 2 * 1) Pm := by
    intro j hj
    have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
    obtain ⟨hE, -, -, -⟩ := hPi3 j (Nat.le_of_succ_le hjm)
    refine ((hA j hj).piSmul hE).piCongr fun t ht ↦ ?_
    rcases Nat.eq_zero_or_pos j with hz | hpos
    · subst hz
      change (S.ramp P N1 k 0 t * S.Aamp P N1 0 t) • S.ehat 0 t = S.Aamp P N1 0 t • S.ehat 0 t
      unfold SkeletonReadout.ramp
      rw [ite_eq_left rfl, one_mul]
    · change (S.ramp P N1 k j t * S.Aamp P N1 j t) • S.ehat j t = S.Aamp P N1 j t • S.ehat j t
      rw [hFact_ramp j hpos hjm t ht, one_mul]
  have hsum := (IsPiControlled.piSum (Finset.range m) hSched_Pi hterm).piNeg
  have hGb : S.Gbelow P N1 k m =
      fun t ↦ -∑ j ∈ Finset.range m, (S.ramp P N1 k j t * S.Aamp P N1 j t) • S.ehat j t := rfl
  rw [hGb]
  have hSnn : 0 ≤ ∑ j ∈ Finset.range m, (1 + ε) * S.sigma j ^ 2 * 1 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have hSle : ∑ j ∈ Finset.range m, (1 + ε) * S.sigma j ^ 2 * 1 ≤
      cGbelow * S.sigma (m - 1) ^ 2 := by
    have : ∑ j ∈ Finset.range m, (1 + ε) * S.sigma j ^ 2 * 1 =
        (1 + ε) * ∑ j ∈ Finset.range m, S.sigma j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this]
    exact hSched_sigmaSqSum
  exact hsum.piMono le_rfl (fun b _ ↦ le_rfl) (fun b _ ↦
      TransferAux.convSeq_nonneg hCAnn hC'0 b)
    hSched_Pi hSnn hSle

/-- The gradient below is `Π_m`-controlled with the constants of part A2. -/
private theorem Gbelow (W : StageWindows) (A : Letters) (P : DesignParams) (ε N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C C' : ℕ → ℝ) (m : ℕ)
    (hPi3 : Pi3 C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.ehat (fun i t ↦ Mat2.perp (S.ehat i t))
      S.tilt m)
    (hPi5 : Pi5 W A ε C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar (S.Aamp P N1) m)
    (hFact_A_nonneg : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar,
      0 ≤ S.Aamp P N1 j t)
    (hFact_ramp : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar,
      S.ramp P N1 k j t = 1)
    (hFact_AampSmooth : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
      ContDiffOn ℝ ∞ (S.Aamp P N1 j) (Ico (S.tIn m) S.Tstar))
    (hFact_A0 : P.A0 = S.sigma 0 ^ 2)
    (hLet_eps : 0 ≤ ε) (hLet_cU : 0 ≤ A.cUnit) (hLet_cQ : 0 ≤ A.cQ) (hC'0 : ∀ i : ℕ, 0 ≤ C' i)
    (hSched_Pi : 0 ≤ gaugePi P N1 m)
    (hSched_sigmaSqSum : (1 + ε) * ∑ j ∈ Finset.range m, S.sigma j ^ 2 ≤
      cGbelow * S.sigma (m - 1) ^ 2)
    (hC0 : 1 ≤ C 0)
    (hC_A2_G : ∀ b : ℕ, 1 ≤ b → b ≤ Q P m →
      convSeq (fun i ↦ 1 + C' i * (A.cUnit + A.cQ ^ i)) C' b ≤ C b) :
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.Gbelow P N1 k m)
      (cGbelow * S.sigma (m - 1) ^ 2) (gaugePi P N1 m) := by
  have hS0 : 0 ≤ cGbelow * S.sigma (m - 1) ^ 2 :=
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (S.sigma j))).trans
      hSched_sigmaSqSum
  refine StrainFrame.piRepack (Gbelow_raw W A P ε N1 k S C' m hPi3 hPi5 hFact_A_nonneg
    hFact_ramp hFact_AampSmooth hFact_A0 hLet_eps hLet_cU hLet_cQ hC'0 hSched_Pi hSched_sigmaSqSum)
    (fun t ht ↦ ?_) hC_A2_G hS0 hSched_Pi
  calc ‖S.Gbelow P N1 k m t‖ ≤ (1 + ε) * ∑ j ∈ Finset.range m, S.sigma j ^ 2 :=
        norm_Gbelow_le P N1 ε k S m t
          (fun j hj hjm ↦ ⟨hFact_A_nonneg j hj hjm t ht, (hPi5 j hj hjm).1 t ht⟩)
          (fun j hj hjm ↦ hFact_ramp j hj hjm t ht) hFact_A0 hLet_eps
    _ ≤ cGbelow * S.sigma (m - 1) ^ 2 := hSched_sigmaSqSum
    _ = 1 * (cGbelow * S.sigma (m - 1) ^ 2) := (one_mul _).symm
    _ ≤ C 0 * (cGbelow * S.sigma (m - 1) ^ 2) := mul_le_mul_of_nonneg_right hC0 hS0

/-- `Nᵀ G = ∑_i ⟪G, N e_i⟫ e_i`. -/
private theorem transpose_apply_eq_sum (N : Mat2) (G : R2) :
    Mat2.transpose N G = ∑ i : Fin 2, inner ℝ G (N (e i)) • e i := by
  apply Mat2.ext_coord
  · rw [Mat2.transpose, Mat2.adjoint_coord, Fin.sum_univ_two, inner_coord, inner_coord]
    simp [e]
  · rw [Mat2.transpose, Mat2.adjoint_coord, Fin.sum_univ_two, inner_coord, inner_coord]
    simp [e]

/-- Evaluation at a basis vector has norm at most `1`. -/
private theorem norm_applyE_le (i : Fin 2) :
    ‖(ContinuousLinearMap.apply ℝ R2 (e i) : (R2 →L[ℝ] R2) →L[ℝ] R2)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun N ↦ ?_
  rw [ContinuousLinearMap.apply_apply, one_mul]
  calc ‖N (e i)‖ ≤ ‖N‖ * ‖(e i : R2)‖ := N.le_opNorm _
    _ = ‖N‖ := by rw [iteratedFDeriv_iterPartial_aux2, mul_one]

/-- The pulled back gradient `Mᵀ G_below` is `Π_m`-controlled from the controls of `M` and
`G_below`. -/
private theorem Gtilde (_A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (C CG CM : ℕ → ℝ) (K : ℝ) (m : ℕ)
    (hM : IsPiControlled CM (Q P m - 1) (S.tIn m) S.Tstar (S.M m) K (gaugePi P N1 m))
    (hFrame : ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.M m t‖ ≤ K)
    (hG : IsPiControlled CG (Q P m) (S.tIn m) S.Tstar (S.Gbelow P N1 k m)
      (cGbelow * S.sigma (m - 1) ^ 2) (gaugePi P N1 m))
    (hG0 : ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.Gbelow P N1 k m t‖ ≤ cGbelow * S.sigma (m - 1) ^ 2)
    (hK : 0 ≤ K) (hCG : ∀ b : ℕ, 0 ≤ CG b) (hCM : ∀ b : ℕ, 0 ≤ CM b)
    (hSched_Pi : 0 ≤ gaugePi P N1 m)
    (hSched_Gtilde : K * (cGbelow * S.sigma (m - 1) ^ 2) ≤ gaugePi P N1 m ^ 2)
    (hC0 : 1 ≤ C 0)
    (hC_A2_Gtilde : ∀ b : ℕ, 1 ≤ b → b ≤ Q P m - 1 → 2 * convSeq CG CM b ≤ C b) :
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar
      (fun t ↦ Mat2.transpose (S.M m t) (S.Gbelow P N1 k m t)) (gaugePi P N1 m ^ 2)
      (gaugePi P N1 m) := by
  set Pm := gaugePi P N1 m
  set SG := cGbelow * S.sigma (m - 1) ^ 2
  have hMe : ∀ i : Fin 2,
      IsPiControlled CM (Q P m - 1) (S.tIn m) S.Tstar (fun t ↦ S.M m t (e i)) K Pm := fun i ↦
    (hM.piClm (ContinuousLinearMap.apply ℝ R2 (e i)) (norm_applyE_le i)).piCongr
      fun t _ ↦ rfl
  have hGq : IsPiControlled CG (Q P m - 1) (S.tIn m) S.Tstar (S.Gbelow P N1 k m) SG Pm :=
    hG.piOfLe (Nat.sub_le _ _)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      IsPiControlled (convSeq CG CM) (Q P m - 1) (S.tIn m) S.Tstar
        (fun t ↦ inner ℝ (S.Gbelow P N1 k m t) (S.M m t (e i)) • e i) (SG * K) Pm := by
    intro i _
    have h := hGq.piBilin (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (norm_innerSL_le ℝ) (hMe i)
    exact (h.piCongr fun t _ ↦ rfl).piSmulConst (e i) (by rw [iteratedFDeriv_iterPartial_aux2])
  have hsum := IsPiControlled.piSum Finset.univ hSched_Pi hterm
  have hF : IsPiControlled (convSeq CG CM) (Q P m - 1) (S.tIn m) S.Tstar
      (fun t ↦ Mat2.transpose (S.M m t) (S.Gbelow P N1 k m t)) (∑ _ : Fin 2, SG * K) Pm :=
    hsum.piCongr fun t _ ↦ transpose_apply_eq_sum _ _
  have hPm2 : 0 ≤ Pm ^ 2 := pow_nonneg hSched_Pi _
  refine pi_of_bounds_sized (S₀ := K * SG)
      (D := fun b ↦ convSeq CG CM b * (∑ _ : Fin 2, SG * K))
    hSched_Pi hF.1 (fun t ht ↦ ?_) (fun b _ hb t ht ↦ ?_) ?_ (fun b hb1 hb ↦ ?_)
  · calc ‖Mat2.transpose (S.M m t) (S.Gbelow P N1 k m t)‖
        ≤ ‖Mat2.transpose (S.M m t)‖ * ‖S.Gbelow P N1 k m t‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖S.M m t‖ * ‖S.Gbelow P N1 k m t‖ := by rw [Mat2.opNorm_transpose]
      _ ≤ K * SG := mul_le_mul (hFrame t ht) (hG0 t ht) (norm_nonneg _) hK
  · calc ‖iteratedDerivWithin b (fun t ↦ Mat2.transpose (S.M m t) (S.Gbelow P N1 k m t))
          (Ico (S.tIn m) S.Tstar) t‖
        ≤ convSeq CG CM b * Pm ^ b * ∑ _ : Fin 2, SG * K := hF.2 b hb t ht
      _ = convSeq CG CM b * (∑ _ : Fin 2, SG * K) * Pm ^ b := by ring
  · calc K * SG ≤ Pm ^ 2 := hSched_Gtilde
      _ = 1 * Pm ^ 2 := (one_mul _).symm
      _ ≤ C 0 * Pm ^ 2 := mul_le_mul_of_nonneg_right hC0 hPm2
  · have hcv : 0 ≤ convSeq CG CM b := TransferAux.convSeq_nonneg hCG hCM b
    calc convSeq CG CM b * ∑ _ : Fin 2, SG * K = 2 * convSeq CG CM b * (K * SG) := by cas
      _ ≤ 2 * convSeq CG CM b * Pm ^ 2 :=
          mul_le_mul_of_nonneg_left hSched_Gtilde (by positivity)
      _ ≤ C b * Pm ^ 2 := mul_le_mul_of_nonneg_right (hC_A2_Gtilde b hb1 hb) hPm2

/-- From item 6: `|ζ_m|²` is `Π_m`-controlled. -/
private theorem zetaSq (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C C' : ℕ → ℝ) (m : ℕ)
    (hPi6 : Pi6 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.zeta
      (fun j t ↦ Mat2.perp (S.zeta j t)) m)
    (hC0 : 1 ≤ C 0) (hC_A2_zeta : ∀ b, 1 ≤ b → b ≤ Q P m → C' b ≤ C b) (hPi : 0 ≤ gaugePi P N1 m)
    (hLet_zetaSq_nonneg : 0 ≤ (cZetaSq W)) (hLet_zetaSq0 : W.zetaHi ^ 2 ≤ (cZetaSq W)) :
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (fun t ↦ ‖S.zeta m t‖ ^ 2) (cZetaSq W)
      (gaugePi P N1 m) := by
  obtain ⟨hwin, -, -, -, hκ, -⟩ := hPi6
  refine StrainFrame.piRepack hκ (fun t ht ↦ ?_) hC_A2_zeta hLet_zetaSq_nonneg hPi
  have h1 : ‖S.zeta m t‖ ^ 2 ≤ W.zetaHi ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hwin t ht).2 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

/-- From item 6: the horizontal component `ζ_m 0` is `Π_m`-controlled. -/
private theorem zeta1 (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C C' : ℕ → ℝ) (m : ℕ)
    (hPi6 : Pi6 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.zeta
      (fun j t ↦ Mat2.perp (S.zeta j t)) m)
    (hC0 : 1 ≤ C 0) (hC'0 : ∀ i, 0 ≤ C' i) (hC_A2_zeta : ∀ b, 1 ≤ b → b ≤ Q P m → C' b ≤ C b)
    (hPi : 0 ≤ gaugePi P N1 m) (hLet_zetaHi_nonneg : 0 ≤ W.zetaHi)
    (hLet_zeta1 : W.zetaHi ≤ (cZeta1 W)) :
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (fun t ↦ (S.zeta m t) 0) (cZeta1 W)
      (gaugePi P N1 m) := by
  obtain ⟨hwin, -, hζ, -, -, -⟩ := hPi6
  have hbig := (hζ.piCoord 0).piMono le_rfl (fun b _ ↦ le_rfl) (fun b _ ↦ hC'0 b) hPi
    hLet_zetaHi_nonneg hLet_zeta1
  refine StrainFrame.piRepack hbig (fun t ht ↦ ?_) hC_A2_zeta
    (hLet_zetaHi_nonneg.trans hLet_zeta1) hPi
  rw [Real.norm_eq_abs]
  have h1 : |(S.zeta m t) 0| ≤ (cZeta1 W) :=
    ((BoussinesqBlowup.abs_apply_le_norm _ 0).trans (hwin t ht).2).trans hLet_zeta1
  nlinarith [hLet_zetaHi_nonneg.trans hLet_zeta1]

/-- `b̂` is `Π_m`-controlled. -/
private theorem bhat (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C C' : ℕ → ℝ) (m : ℕ)
    (hPi6 : Pi6 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.zeta
      (fun j t ↦ Mat2.perp (S.zeta j t)) m)
    (hC0 : 1 ≤ C 0) (hC'0 : ∀ i, 0 ≤ C' i) (hC_A2_bhat : ∀ b, 1 ≤ b → b ≤ Q P m → C' b ≤ C b)
    (hPi : 0 ≤ gaugePi P N1 m) (hLet_zetaHi_nonneg : 0 ≤ W.zetaHi)
    (hFact_sigma_nonneg : 0 ≤ S.sigma (m - 1))
    (hSched_bhat : S.sigma (m - 1) * W.zetaHi ≤ gaugePi P N1 m) :
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.bhat m) (gaugePi P N1 m) (gaugePi P N1 m) := by
  obtain ⟨hwin, -, hζ, -, -, -⟩ := hPi6
  have h := (hζ.piCoord 0).piConstSmul (S.sigma (m - 1))
  rw [abs_of_nonneg hFact_sigma_nonneg] at h
  have hbig := h.piMono le_rfl (fun b _ ↦ le_rfl) (fun b _ ↦ hC'0 b) hPi
    (mul_nonneg hFact_sigma_nonneg hLet_zetaHi_nonneg) hSched_bhat
  refine StrainFrame.piRepack hbig (fun t ht ↦ ?_) hC_A2_bhat hPi hPi
  change ‖S.sigma (m - 1) * (S.zeta m t) 0‖ ≤ C 0 * gaugePi P N1 m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hFact_sigma_nonneg]
  have h1 : S.sigma (m - 1) * |(S.zeta m t) 0| ≤ gaugePi P N1 m :=
    (mul_le_mul_of_nonneg_left ((BoussinesqBlowup.abs_apply_le_norm _ 0).trans (hwin t ht).2)
      hFact_sigma_nonneg).trans hSched_bhat
  nlinarith

/-- `Bamp` is `Π_m`-controlled. -/
private theorem Bamp (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C C' CΩ : ℕ → ℝ) (m : ℕ)
    (hPi6 : Pi6 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.zeta
      (fun j t ↦ Mat2.perp (S.zeta j t)) m)
    (hOmegaHat : IsPiControlled CΩ (Q P m) (S.tIn m) S.Tstar (S.OmegaHat P N1 m)
      (thetaStar P N1 W.CTheta m) (gaugePi P N1 m))
    (hOmegaHat0 : ∀ t ∈ Ico (S.tIn m) S.Tstar,
      ‖S.OmegaHat P N1 m t‖ ≤ thetaStar P N1 W.CTheta m)
    (hC0 : 1 ≤ C 0) (hC'0 : ∀ i, 0 ≤ C' i) (hCΩ0 : ∀ i, 0 ≤ CΩ i)
    (hC_A2_B : ∀ b, 1 ≤ b → b ≤ Q P m → convSeq CΩ C' b ≤ C b) (hPi : 0 ≤ gaugePi P N1 m)
    (hFact_N_pos : 0 < N P N1 m) (hFact_sigma_pos : 0 < S.sigma (m - 1))
    (hLet_thetaStar_nonneg : 0 ≤ thetaStar P N1 W.CTheta m)
    (hLet_kappaInv_nonneg : 0 ≤ (cKappaInv W)) (hLet_Bden_pos : 0 < (cBden W))
    (hLet_Bden : (cKappaInv W) * (cBden W) ≤ 1) (hLet_zetaLo_pos : 0 < W.zetaLo)
    (hLet_B0 : (cBden W) ≤ W.zetaLo ^ 2) :
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.Bamp P N1 m)
      (thetaStar P N1 W.CTheta m / (cBden W * N P N1 m * S.sigma (m - 1))) (gaugePi P N1 m) := by
  obtain ⟨hwin, -, -, -, -, hκinv⟩ := hPi6
  have hprod := (hOmegaHat.piMul hκinv).piConstSmul ((N P N1 m * S.sigma (m - 1))⁻¹)
  have hNσ : 0 < N P N1 m * S.sigma (m - 1) := mul_pos hFact_N_pos hFact_sigma_pos
  rw [abs_of_nonneg (inv_nonneg.2 hNσ.le)] at hprod
  have hN0 : N P N1 m ≠ 0 := hFact_N_pos.ne'
  have hσ0 : S.sigma (m - 1) ≠ 0 := hFact_sigma_pos.ne'
  have hB0 : (cBden W) ≠ 0 := hLet_Bden_pos.ne'
  have heq : EqOn (S.Bamp P N1 m)
      (fun t ↦ (N P N1 m * S.sigma (m - 1))⁻¹ •
        (S.OmegaHat P N1 m t * (‖S.zeta m t‖ ^ 2)⁻¹)) (Ico (S.tIn m) S.Tstar) := by
    intro t ht
    have hζ0 : ‖S.zeta m t‖ ≠ 0 := (hLet_zetaLo_pos.trans_le (hwin t ht).1).ne'
    change S.Omega m t / (N P N1 m ^ 2 * ‖S.zeta m t‖ ^ 2) =
      (N P N1 m * S.sigma (m - 1))⁻¹ • (S.OmegaHat P N1 m t * (‖S.zeta m t‖ ^ 2)⁻¹)
    rw [smul_eq_mul]
    unfold SkeletonReadout.OmegaHat
    field_simp
  have hsize : (N P N1 m * S.sigma (m - 1))⁻¹ * (thetaStar P N1 W.CTheta m * (cKappaInv W))
      ≤ thetaStar P N1 W.CTheta m / (cBden W * N P N1 m * S.sigma (m - 1)) := by
    have h1 : (cKappaInv W) ≤ (cBden W)⁻¹ := by
      rw [← one_div, le_div_iff₀ hLet_Bden_pos]
      exact hLet_Bden
    calc (N P N1 m * S.sigma (m - 1))⁻¹ * (thetaStar P N1 W.CTheta m * (cKappaInv W))
        = thetaStar P N1 W.CTheta m * (cKappaInv W) * (N P N1 m * S.sigma (m - 1))⁻¹ := by ring
      _ ≤ thetaStar P N1 W.CTheta m * (cBden W)⁻¹ * (N P N1 m * S.sigma (m - 1))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hLet_thetaStar_nonneg)
            (inv_nonneg.2 hNσ.le)
      _ = thetaStar P N1 W.CTheta m / (cBden W * N P N1 m * S.sigma (m - 1)) := by ring
  have hS : 0 ≤ thetaStar P N1 W.CTheta m / (cBden W * N P N1 m * S.sigma (m - 1)) :=
    div_nonneg hLet_thetaStar_nonneg (mul_pos (mul_pos hLet_Bden_pos hFact_N_pos)
      hFact_sigma_pos).le
  have hbig := (hprod.piCongr heq).piMono le_rfl (fun b _ ↦ le_rfl)
    (fun b _ ↦ TransferAux.convSeq_nonneg hCΩ0 hC'0 b) hPi
    (mul_nonneg (inv_nonneg.2 hNσ.le) (mul_nonneg hLet_thetaStar_nonneg hLet_kappaInv_nonneg))
    hsize
  refine StrainFrame.piRepack hbig (fun t ht ↦ ?_) hC_A2_B hS hPi
  have hζlo : W.zetaLo ≤ ‖S.zeta m t‖ := (hwin t ht).1
  have hΩ := hOmegaHat0 t ht
  rw [Real.norm_eq_abs] at hΩ ⊢
  rw [heq ht]
  change |(N P N1 m * S.sigma (m - 1))⁻¹ • (S.OmegaHat P N1 m t * (‖S.zeta m t‖ ^ 2)⁻¹)| ≤ _
  rw [smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hNσ.le),
    abs_of_nonneg (inv_nonneg.2 (sq_nonneg ‖S.zeta m t‖))]
  have h2 : (‖S.zeta m t‖ ^ 2)⁻¹ ≤ (cBden W)⁻¹ :=
    inv_anti₀ hLet_Bden_pos (hLet_B0.trans (pow_le_pow_left₀ hLet_zetaLo_pos.le hζlo 2))
  have h3 : |S.OmegaHat P N1 m t| * (‖S.zeta m t‖ ^ 2)⁻¹
      ≤ thetaStar P N1 W.CTheta m * (cBden W)⁻¹ :=
    mul_le_mul hΩ h2 (inv_nonneg.2 (sq_nonneg _)) hLet_thetaStar_nonneg
  calc (N P N1 m * S.sigma (m - 1))⁻¹ * (|S.OmegaHat P N1 m t| * (‖S.zeta m t‖ ^ 2)⁻¹)
      ≤ (N P N1 m * S.sigma (m - 1))⁻¹ * (thetaStar P N1 W.CTheta m * (cBden W)⁻¹) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hNσ.le)
    _ = 1 * (thetaStar P N1 W.CTheta m / (cBden W * N P N1 m * S.sigma (m - 1))) := by ring
    _ ≤ C 0 * (thetaStar P N1 W.CTheta m / (cBden W * N P N1 m * S.sigma (m - 1))) :=
        mul_le_mul_of_nonneg_right hC0 hS

/-- The coefficient `c₁` is `Π_m`-controlled. -/
private theorem c1 (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C C' CG : ℕ → ℝ) (m : ℕ)
    (hPi6 : Pi6 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.zeta
      (fun j t ↦ Mat2.perp (S.zeta j t)) m)
    (hG : IsPiControlled CG (Q P m) (S.tIn m) S.Tstar (S.Gbelow P N1 k m)
      (cGbelow * S.sigma (m - 1) ^ 2) (gaugePi P N1 m))
    (hG0 : ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.Gbelow P N1 k m t‖ ≤ cGbelow * S.sigma (m - 1) ^ 2)
    (hC0 : 1 ≤ C 0) (hC'0 : ∀ i, 0 ≤ C' i) (hCG0 : ∀ i, 0 ≤ CG i)
    (hC_A2_c1 : ∀ b, 1 ≤ b → b ≤ Q P m → convSeq C' CG b ≤ C b) (hPi : 0 ≤ gaugePi P N1 m)
    (hLet_zetaHi_nonneg : 0 ≤ W.zetaHi) (hLet_Gbelow_nonneg : 0 ≤ cGbelow)
    (hFact_sigma_nonneg : 0 ≤ S.sigma (m - 1))
    (hSched_c1 : W.zetaHi * cGbelow * S.sigma (m - 1) ≤ (cC1 W) * gaugePi P N1 m) :
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar
      (fun t ↦ inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t))
      (cC1 W * S.sigma (m - 1) * gaugePi P N1 m) (gaugePi P N1 m) := by
  obtain ⟨hwin, -, -, hζperp, -, -⟩ := hPi6
  have h := hζperp.piBilin (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (norm_innerSL_le ℝ) hG
  have hsize : W.zetaHi * (cGbelow * S.sigma (m - 1) ^ 2)
      ≤ (cC1 W) * S.sigma (m - 1) * gaugePi P N1 m := by nlinarith
  have hS0 : 0 ≤ W.zetaHi * (cGbelow * S.sigma (m - 1) ^ 2) := by positivity
  have hbig := h.piMono le_rfl (fun b _ ↦ le_rfl) (fun b _ ↦
      TransferAux.convSeq_nonneg hC'0 hCG0 b)
    hPi hS0 hsize
  refine StrainFrame.piRepack hbig (fun t ht ↦ ?_) hC_A2_c1 (hS0.trans hsize) hPi
  have h1 : ‖inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t)‖
      ≤ W.zetaHi * (cGbelow * S.sigma (m - 1) ^ 2) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [Mat2.norm_perp_eq]
    exact mul_le_mul (hwin t ht).2 (hG0 t ht) (norm_nonneg _) hLet_zetaHi_nonneg
  nlinarith [hS0.trans hsize]

/-- Transposition of planar matrices as a linear map. -/
noncomputable def thmAA2TransposeLin : Mat2 →ₗ[ℝ] Mat2 where
  toFun := Mat2.transpose
  map_add' A B := by simp [Mat2.transpose]
  map_smul' c A := by simp [Mat2.transpose]

/-- Transposition as a continuous linear map. -/
noncomputable def thmAA2TransposeL : Mat2 →L[ℝ] Mat2 :=
  LinearMap.toContinuousLinearMap thmAA2TransposeLin

/-- `thmAA2TransposeL` applies `Mat2.transpose`. -/
private theorem transposeL_apply (A : Mat2) : thmAA2TransposeL A = Mat2.transpose A := rfl

/-- Transposition has norm at most `1`. -/
private theorem norm_transposeL_le : ‖thmAA2TransposeL‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  rw [transposeL_apply, Mat2.opNorm_transpose, one_mul]

/-- The Leibniz convolution of the flow map constants with themselves. -/
noncomputable def thmAA2CopConst (CM : ℕ → ℝ) : ℕ → ℝ := convSeq CM CM

/-- The product `M⁻¹ M⁻ᵀ` of flow maps is `Π_m`-controlled. -/
private theorem Cop (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (C CM : ℕ → ℝ) (m : ℕ)
    (K : ℝ)
    (hMinv : IsPiControlled CM (Q P m - 1) (S.tIn m) S.Tstar (S.Minv m) K (gaugePi P N1 m))
    (hK : 0 ≤ K) (hSched_K2 : K ^ 2 ≤ gaugePi P N1 m) (hPi : 0 ≤ gaugePi P N1 m)
    (hC : IsConstSeq C) (hC_A2_Cop : ∀ b, thmAA2CopConst CM b ≤ C b) :
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar
      (fun t ↦ (S.Minv m t).comp (Mat2.transpose (S.Minv m t))) (gaugePi P N1 m)
      (gaugePi P N1 m) := by
  have hT := hMinv.piClm thmAA2TransposeL norm_transposeL_le
  have hB := hMinv.piBilin (ContinuousLinearMap.compL ℝ R2 R2 R2)
    (ContinuousLinearMap.norm_compL_le ℝ R2 R2 R2) hT
  simp only [ContinuousLinearMap.compL_apply, transposeL_apply] at hB
  refine hB.piMono le_rfl (fun b _ ↦ hC_A2_Cop b) (fun b _ ↦ zero_le_one.trans (hC b)) hPi
    (mul_nonneg hK hK) ?_
  rw [← sq]
  exact hSched_K2

/-- A product of flow maps is `Π_m`-controlled from the control of `M⁻¹`. -/
private theorem Cp_of_frame (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (C CM : ℕ → ℝ)
    (m : ℕ) (K : ℝ)
    (hMinv : IsPiControlled CM (Q P m - 1) (S.tIn m) S.Tstar (S.Minv m) K (gaugePi P N1 m))
    (hFact_p : ‖S.p m‖ ≤ 1) (hK : 0 ≤ K) (hSched_K2 : K ^ 2 ≤ gaugePi P N1 m)
    (hPi : 0 ≤ gaugePi P N1 m) (hC : IsConstSeq C) (hC_A2_Cp : ∀ b, convSeq CM CM b ≤ C b) :
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar
      (fun t ↦ ((S.Minv m t).comp (Mat2.transpose (S.Minv m t))) (S.p m)) (gaugePi P N1 m)
      (gaugePi P N1 m) := by
  have hT := hMinv.piClm thmAA2TransposeL norm_transposeL_le
  have hB := hMinv.piBilin (ContinuousLinearMap.compL ℝ R2 R2 R2)
    (ContinuousLinearMap.norm_compL_le ℝ R2 R2 R2) hT
  simp only [ContinuousLinearMap.compL_apply, transposeL_apply] at hB
  have hL : ‖(ContinuousLinearMap.apply ℝ R2 (S.p m) : Mat2 →L[ℝ] R2)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
    rw [ContinuousLinearMap.apply_apply, one_mul]
    calc ‖A (S.p m)‖ ≤ ‖A‖ * ‖S.p m‖ := A.le_opNorm _
      _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hFact_p (norm_nonneg _)
      _ = ‖A‖ := mul_one _
  have h := hB.piClm (ContinuousLinearMap.apply ℝ R2 (S.p m)) hL
  simp only [ContinuousLinearMap.apply_apply] at h
  refine h.piMono le_rfl (fun b _ ↦ hC_A2_Cp b) (fun b _ ↦ zero_le_one.trans (hC b)) hPi
    (mul_nonneg hK hK) ?_
  rw [← sq]
  exact hSched_K2

/-- The image `M⁻¹ e₁` is `Π_m`-controlled. -/
private theorem e1 (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (C CM : ℕ → ℝ) (m : ℕ)
    (K : ℝ)
    (hMinv : IsPiControlled CM (Q P m - 1) (S.tIn m) S.Tstar (S.Minv m) K (gaugePi P N1 m))
    (hK : 0 ≤ K) (hSched_K : K ≤ gaugePi P N1 m) (hPi : 0 ≤ gaugePi P N1 m)
    (hC : IsConstSeq C) (hC_A2_e1 : ∀ b, CM b ≤ C b) :
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar (fun t ↦ S.Minv m t (e 0)) (gaugePi P N1 m)
      (gaugePi P N1 m) := by
  have hL : ‖(ContinuousLinearMap.apply ℝ R2 (e 0) : Mat2 →L[ℝ] R2)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
    rw [ContinuousLinearMap.apply_apply, one_mul]
    calc ‖A (e 0)‖ ≤ ‖A‖ * ‖(e 0 : R2)‖ := A.le_opNorm _
      _ = ‖A‖ := by rw [iteratedFDeriv_iterPartial_aux2, mul_one]
  have h := hMinv.piClm (ContinuousLinearMap.apply ℝ R2 (e 0)) hL
  simp only [ContinuousLinearMap.apply_apply] at h
  exact h.piMono le_rfl (fun b _ ↦ hC_A2_e1 b) (fun b _ ↦ zero_le_one.trans (hC b)) hPi hK
    hSched_K

/-- In polar form with `ζ_m ≠ 0`, the coefficient `â` in closed form. -/
theorem ahat_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (t : ℝ) (h : S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hz : S.zeta m t ≠ 0) :
    S.ahat P N1 k m t = -(S.sigma (m - 1))⁻¹ •
      (inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t) * (‖S.zeta m t‖ ^ 2)⁻¹) := by
  have hzn : ‖S.zeta m t‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [Skeleton.StageAux.ReadoutAlong.readout_inner_perp_Gbelow P N1 k S m t h, smul_eq_mul]
  unfold SkeletonReadout.ahat
  by_cases hσ : S.sigma (m - 1) = 0
  · rw [hσ]; simp
  · field_simp

/-- The size bound on `â`. -/
theorem ahat_norm_le (W : StageWindows) (_A : Letters) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ)
    (hpol : S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hζlo : W.zetaLo ≤ ‖S.zeta m t‖) (hLet_zetaLo : 0 < W.zetaLo) (hσ : 0 < S.sigma (m - 1))
    (hG0 : ‖S.Gbelow P N1 k m t‖ ≤ cGbelow * S.sigma (m - 1) ^ 2)
    (hSched_ahat0 : cGbelow * S.sigma (m - 1) ≤ W.zetaLo * gaugePi P N1 m) :
    ‖S.ahat P N1 k m t‖ ≤ gaugePi P N1 m := by
  have hzpos : 0 < ‖S.zeta m t‖ := lt_of_lt_of_le hLet_zetaLo hζlo
  have hid := Skeleton.StageAux.ReadoutAlong.readout_inner_perp_Gbelow P N1 k S m t hpol
  have hcs : |inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t)|
      ≤ ‖S.zeta m t‖ * ‖S.Gbelow P N1 k m t‖ := by
    rw [← Mat2.norm_perp_eq (S.zeta m t)]
    exact abs_real_inner_le_norm _ _
  rw [hid, abs_neg, abs_mul, abs_of_pos hzpos] at hcs
  have hcalG : |S.calG P N1 k m t| ≤ ‖S.Gbelow P N1 k m t‖ := le_of_mul_le_mul_left hcs hzpos
  have hnum : |S.calG P N1 k m t| ≤ cGbelow * S.sigma (m - 1) ^ 2 := le_trans hcalG hG0
  have hden : W.zetaLo * S.sigma (m - 1) ≤ ‖S.zeta m t‖ * S.sigma (m - 1) :=
    mul_le_mul_of_nonneg_right hζlo hσ.le
  have hdenpos : 0 < W.zetaLo * S.sigma (m - 1) := mul_pos hLet_zetaLo hσ
  unfold SkeletonReadout.ahat
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hzpos, abs_of_pos hσ]
  calc |S.calG P N1 k m t| / (‖S.zeta m t‖ * S.sigma (m - 1))
      ≤ cGbelow * S.sigma (m - 1) ^ 2 / (W.zetaLo * S.sigma (m - 1)) :=
        div_le_div₀ (le_trans (abs_nonneg _) hnum) hnum hdenpos hden
    _ = cGbelow * S.sigma (m - 1) / W.zetaLo := by field_simp
    _ ≤ gaugePi P N1 m := by rw [div_le_iff₀ hLet_zetaLo]; linarith

/-- `â` is `Π_m`-controlled. -/
private theorem ahat (W : StageWindows) (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (C C' CG : ℕ → ℝ) (m : ℕ)
    (hζperp : IsPiControlled C' (Q P m) (S.tIn m) S.Tstar (fun t ↦ Mat2.perp (S.zeta m t)) W.zetaHi
      (gaugePi P N1 m))
    (hκinv : IsPiControlled C' (Q P m) (S.tIn m) S.Tstar (fun t ↦
      (‖S.zeta m t‖ ^ 2)⁻¹) (cKappaInv W)
      (gaugePi P N1 m))
    (hG : IsPiControlled CG (Q P m) (S.tIn m) S.Tstar (S.Gbelow P N1 k m)
      (cGbelow * S.sigma (m - 1) ^ 2) (gaugePi P N1 m))
    (hG0 : ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.Gbelow P N1 k m t‖ ≤ cGbelow * S.sigma (m - 1) ^ 2)
    (hζlo : ∀ t ∈ Ico (S.tIn m) S.Tstar, W.zetaLo ≤ ‖S.zeta m t‖)
    (hFact_polar : ∀ t ∈ Ico (S.tIn m) S.Tstar, S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hFact_sigma : 0 < S.sigma (m - 1))
    (hP : 0 ≤ gaugePi P N1 m) (hLet_zetaLo : 0 < W.zetaLo) (hLet_zetaHi : 0 ≤ W.zetaHi)
    (hLet_cG : 0 ≤ cGbelow) (hLet_cK : 0 ≤ (cKappaInv W)) (hC'0 : ∀ i, 0 ≤ C' i)
    (hCG0 : ∀ i, 0 ≤ CG i)
    (hSched_ahat0 : cGbelow * S.sigma (m - 1) ≤ W.zetaLo * gaugePi P N1 m)
    (hSched_ahat : W.zetaHi * cGbelow * (cKappaInv W) * S.sigma (m - 1) ≤ gaugePi P N1 m)
    (hC0 : 1 ≤ C 0)
    (hC_A2_ahat : ∀ b : ℕ, 1 ≤ b → b ≤ Q P m → convSeq (convSeq C' CG) C' b ≤ C b) :
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.ahat P N1 k m) (gaugePi P N1 m)
      (gaugePi P N1 m) := by
  have hc1 : IsPiControlled (convSeq C' CG) (Q P m) (S.tIn m) S.Tstar
      (fun t ↦ inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t))
      (W.zetaHi * (cGbelow * S.sigma (m - 1) ^ 2)) (gaugePi P N1 m) :=
    IsPiControlled.piBilin (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (norm_innerSL_le ℝ) hζperp hG
  have hprod := IsPiControlled.piMul hc1 hκinv
  have hsm := IsPiControlled.piConstSmul hprod (-(S.sigma (m - 1))⁻¹)
  have hzne : ∀ t ∈ Ico (S.tIn m) S.Tstar, S.zeta m t ≠ 0 := fun t ht ↦
    norm_ne_zero_iff.mp (lt_of_lt_of_le hLet_zetaLo (hζlo t ht)).ne'
  have hah : IsPiControlled (convSeq (convSeq C' CG) C') (Q P m) (S.tIn m) S.Tstar (S.ahat P N1 k m)
      (|(-(S.sigma (m - 1))⁻¹)| * (W.zetaHi * (cGbelow * S.sigma (m - 1) ^ 2) * (cKappaInv W)))
      (gaugePi P N1 m) :=
    hsm.piCongr fun t ht ↦ ahat_eq P N1 k S m t (hFact_polar t ht) (hzne t ht)
  have hsize : |(-(S.sigma (m - 1))⁻¹)| *
      (W.zetaHi * (cGbelow * S.sigma (m - 1) ^ 2) * (cKappaInv W))
      = W.zetaHi * cGbelow * (cKappaInv W) * S.sigma (m - 1) := by
    rw [abs_neg, abs_inv, abs_of_pos hFact_sigma]
    field_simp
  rw [hsize] at hah
  have hbig0 : ∀ b, 0 ≤ convSeq (convSeq C' CG) C' b :=
    TransferAux.convSeq_nonneg (TransferAux.convSeq_nonneg hC'0 hCG0) hC'0
  have hbig : IsPiControlled (convSeq (convSeq C' CG) C') (Q P m) (S.tIn m) S.Tstar
      (S.ahat P N1 k m)
      (gaugePi P N1 m) (gaugePi P N1 m) :=
    hah.piMono le_rfl (fun b _ ↦ le_rfl) (fun b _ ↦ hbig0 b) hP (by positivity) hSched_ahat
  refine StrainFrame.piRepack hbig (fun t ht ↦ ?_) hC_A2_ahat hP hP
  have h0 := ahat_norm_le W A P N1 k S m t (hFact_polar t ht) (hζlo t ht) hLet_zetaLo
    hFact_sigma (hG0 t ht) hSched_ahat0
  nlinarith

/-- `Θ_m` is smooth on `[t_in(m), T*)`. -/
private theorem Theta_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (S.Theta m) (Ico (S.tIn m) S.Tstar) := (hS.junctions.1 m hm).2.2.2.2.1

/-- `Ω_j` is smooth on `[t_in(m), T*)` for `j ≤ m`. -/
private theorem Omega_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    ContDiffOn ℝ ∞ (S.Omega j) (Ico (S.tIn m) S.Tstar) :=
  (hS.junctions.1 j hj).2.2.2.2.2.mono (TimeRegularity.StrainFrameControl.Ico_subset_Ico hS hj hjm)

/-- `ζ_j` is smooth on `[t_in(m), T*)` for `j ≤ m`. -/
private theorem zeta_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    ContDiffOn ℝ ∞ (S.zeta j) (Ico (S.tIn m) S.Tstar) :=
  (hS.junctions.1 j hj).2.2.1.mono (TimeRegularity.StrainFrameControl.Ico_subset_Ico hS hj hjm)

/-- `Ω̂_m` is smooth on `[t_in(m), T*)`. -/
private theorem OmegaHat_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (S.OmegaHat P N1 m) (Ico (S.tIn m) S.Tstar) := by
  unfold SkeletonReadout.OmegaHat
  exact (contDiffOn_const.mul (Omega_smooth hS hm le_rfl)).div_const _

/-- `ζ_j ≠ 0` there when `ζ_lo > 0`. -/
private theorem zeta_ne {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hLo : 0 < W.zetaLo)
    {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j ≤ m) {t : ℝ} (ht : t ∈ Ico (S.tIn m) S.Tstar) : S.zeta j t ≠ 0 := by
  have h := (hS.zeta_window hj (TimeRegularity.StrainFrameControl.Ico_subset_Ico hS hj hjm ht)).1
  exact norm_pos_iff.1 (hLo.trans_le h)

/-- `A_j` is smooth there. -/
private theorem Aamp_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hLo : 0 < W.zetaLo)
    {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j ≤ m) : ContDiffOn ℝ ∞ (S.Aamp P N1 j) (Ico (S.tIn m) S.Tstar) := by
  have hj0 : j ≠ 0 := by omega
  have hζ := zeta_smooth hS hj hjm
  have hΘ : ContDiffOn ℝ ∞ (S.Theta j) (Ico (S.tIn m) S.Tstar) :=
    (hS.junctions.1 j hj).2.2.2.2.1.mono
        (TimeRegularity.StrainFrameControl.Ico_subset_Ico hS hj hjm)
  have h : ContDiffOn ℝ ∞ (fun t ↦ N P N1 j * ‖S.zeta j t‖ * -S.Theta j t)
      (Ico (S.tIn m) S.Tstar) :=
    (contDiffOn_const.mul (hζ.norm ℝ fun t ht ↦ zeta_ne hS hLo hj hjm ht)).mul hΘ.neg
  refine h.congr fun t _ ↦ ?_
  simp [SkeletonReadout.Aamp, SkeletonReadout.Pamp, hj0]

/-- `A_j ≥ 0` for the landed layers. -/
private theorem Aamp_nonneg {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hε : ε ≤ 1) {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j + 1 ≤ m) {t : ℝ} (ht : t ∈ Ico (S.tIn m) S.Tstar) : 0 ≤ S.Aamp P N1 j t := by
  have htB : t ∈ Ico (S.tB j) S.Tstar := by
    refine ⟨?_, ht.2⟩
    have h1 := hS.tB_eq_tIn_succ hj
    have h2 := TimeRegularity.SizesZ2Closed.tIn_mono hS (by omega : 1 ≤ j + 1) hjm
    rw [h1]; exact h2.trans ht.1
  have h := (hS.A_over_sigma_sq hj htB).1
  have : 0 ≤ (1 - ε) * S.sigma j ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- The squares of the scales sum to at most a multiple of the last one. -/
private theorem sigmaSq_sum {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S)
    (hSF : ScheduleFacts W P ε N1 k S.sigma) (hε : ε < 1)
    (hG : 1 ≤ cGbelow * (1 - ε)) (m : ℕ) (hm : 1 ≤ m) :
    (1 + ε) * ∑ j ∈ Finset.range m, S.sigma j ^ 2 ≤ cGbelow * S.sigma (m - 1) ^ 2 := by
  have hS1 := (hSF m (TimeRegularity.ClockSumsStatement.clockLaw_of_lemmaSFacts hS (m - 1))).1
  obtain ⟨_, _, _, _, hsum, _⟩ := hS1
  have hq : m - 1 + 1 ≤ m := by omega
  have h := (hsum (m - 1) hq).2
  rw [Nat.sub_add_cancel hm] at h
  have h1 : 0 < 1 - ε := by linarith
  have h2 : (1 + ε) * ∑ p ∈ Finset.range m, S.sigma p ^ 2 ≤ (1 - ε)⁻¹ * S.sigma (m - 1) ^ 2 := by
    rw [← div_eq_inv_mul, le_div_iff₀ h1]
    have : (1 + ε) * (∑ p ∈ Finset.range m, S.sigma p ^ 2) * (1 - ε)
        = (1 - ε ^ 2) * ∑ p ∈ Finset.range m, S.sigma p ^ 2 := by ring
    rw [this]; exact h
  have h3 : (1 - ε)⁻¹ ≤ cGbelow := by
    rw [inv_eq_one_div, div_le_iff₀ h1]; exact hG
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))

/-- The flow maps of stage `m` are bounded by a square root of the scales, from the frame law. -/
private theorem frame_sqrt {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hSF : ScheduleFacts W P ε N1 k S.sigma)
    (m : ℕ) (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Ico (S.tIn m) S.Tstar) :
    ‖S.M m t‖ ≤ Real.sqrt (gaugePi P N1 m) ∧ ‖S.Minv m t‖ ≤ Real.sqrt (gaugePi P N1 m) := by
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · have hm1' : m = 1 := by omega
    subst hm1'
    have h1 := hS.f.2.1 t ht
    have hsq1 : 1 ≤ Real.sqrt (gaugePi P N1 1) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (TimeRegularity.StrainFrameControl.gaugePi_one_le hS hSF 1 le_rfl)
    exact ⟨h1.1.le.trans hsq1, h1.2.le.trans hsq1⟩
  · have h := (hS.f.2.2 m hm2).2.2 t ht
    exact ⟨Real.le_sqrt_of_sq_le h.2.2.1, Real.le_sqrt_of_sq_le h.2.2.2.1⟩

/-- `t_in(m) < T*`. -/
private theorem tIn_lt_Tstar {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
      S.tIn m < S.Tstar := by
  obtain ⟨h1, h2, h3, _, h5, _⟩ := hS.b.2.2.1 m hm
  linarith

/-- `σ_{m-1}² ≤ ε Π_m`. -/
private theorem sigmaSq_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hSF : ScheduleFacts W P ε N1 k S.sigma)
    (hP : P.Admissible) (m : ℕ) (hm : 1 ≤ m) : S.sigma (m - 1) ^ 2 ≤ ε * gaugePi P N1 m := by
  obtain ⟨h2, _, h1, _⟩ := TimeRegularity.StrainFrameControl.S8 hS hSF m
  rcases lt_or_eq_of_le hm with hlt | heq
  · exact (h2 m (by omega) le_rfl).2.2.1
  · subst heq
    have h0 : S.sigma 0 ^ 2 = P.A0 := by
      rw [hS.sigma_zero, DesignParams.sigma0, Real.sq_sqrt (zero_le_one.trans hP.one_le_A0)]
    rw [show (1 : ℕ) - 1 = 0 from rfl, h0]
    exact (h1 le_rfl).1

/-- `σ_{m-1} ≤ Π_m` at every stage. -/
private theorem sigma_le_gaugePi_all {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S)
    (hSF : ScheduleFacts W P ε N1 k S.sigma) (hW : W.Valid) (hε : ε ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    S.sigma (m - 1) ≤ gaugePi P N1 m := by
  rcases lt_or_eq_of_le hm with hlt | heq
  · exact TimeRegularity.StrainFrameControl.sigma_le_gauge hS m (by omega)
  · subst heq
    obtain ⟨_, _, h1, _⟩ := TimeRegularity.StrainFrameControl.S8 hS hSF 1
    have h5 := (h1 le_rfl).2.2.2.2.1
    have hP1 := (h1 le_rfl).2.2.1
    have hCW : 1 ≤ W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
    have hσ : 0 ≤ P.sigma0 := Real.sqrt_nonneg _
    rw [show (1 : ℕ) - 1 = 0 from rfl, hS.sigma_zero]
    nlinarith

/-- `C_W σ_{m-1} ≤ ε Π_m`. -/
private theorem CW_sigma_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hSF : ScheduleFacts W P ε N1 k S.sigma)
    (m : ℕ) (hm : 1 ≤ m) : W.CW * S.sigma (m - 1) ≤ ε * gaugePi P N1 m := by
  obtain ⟨h2, _, h1, _⟩ := TimeRegularity.StrainFrameControl.S8 hS hSF m
  rcases lt_or_eq_of_le hm with hlt | heq
  · exact (h2 m (by omega) le_rfl).2.2.2.2.2.2.1
  · subst heq
    rw [show (1 : ℕ) - 1 = 0 from rfl, hS.sigma_zero]
    exact (h1 le_rfl).2.2.2.2.1

/-- `ζ_hi σ_{m-1} ≤ ε Π_m`, given the first stage case. -/
private theorem zetaHi_sigma_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hSF : ScheduleFacts W P ε N1 k S.sigma)
    (m : ℕ) (hm : 1 ≤ m) (hone : W.zetaHi * S.sigma 0 ≤ ε * gaugePi P N1 1) :
    W.zetaHi * S.sigma (m - 1) ≤ ε * gaugePi P N1 m := by
  obtain ⟨h2, _⟩ := TimeRegularity.StrainFrameControl.S8 hS hSF m
  rcases lt_or_eq_of_le hm with hlt | heq
  · exact (h2 m (by omega) le_rfl).2.2.2.2.2.2.2.1
  · subst heq; exact hone

/-- The letter gauge is at least `2` and at least `cKappaInv`. -/
private theorem gauge_ge (W : StageWindows) (A : Letters) (P : DesignParams) :
    2 ≤ letterGauge W A P ∧ (cKappaInv W) ≤ letterGauge W A P := by
  unfold letterGauge cKappaInv
  refine ⟨?_, ?_⟩ <;>
    linarith [sq_nonneg W.CW, sq_nonneg W.Cvth, sq_nonneg W.Cphi, sq_nonneg W.zetaHi,
      sq_nonneg W.zetaLo⁻¹, sq_nonneg W.COmHat, sq_nonneg W.rhoPlus, sq_nonneg W.CWall,
      sq_nonneg A.cUnit,
      sq_nonneg A.cQ, sq_nonneg A.cZetaDer,
      sq_nonneg A.cCross, sq_nonneg P.cLam,
      sq_nonneg P.cLam⁻¹, sq_nonneg P.zPlus, sq_nonneg P.psiPlus, sq_nonneg P.sStar,
      sq_nonneg P.Lambda1, sq_nonneg P.H2]

/-- `2 ε G ≤ 1` from `EpsSmall`. -/
private theorem two_eps_gauge {W : StageWindows} {A : Letters} {P : DesignParams} {ε : ℝ}
    (hE : EpsSmall W A P ε) : 2 * ε * letterGauge W A P ≤ 1 := by
  obtain ⟨hε0, hε⟩ := hE
  obtain ⟨hg2, _⟩ := gauge_ge W A P
  have hg1 : 1 ≤ letterGauge W A P := by linarith
  have hpow : letterGauge W A P ^ 2 ≤ letterGauge W A P ^ 8 :=
    pow_le_pow_right₀ hg1 (by norm_num)
  have h1 : ε * letterGauge W A P ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hpow hε0).trans hε
  have hg0 : 0 ≤ letterGauge W A P := by linarith
  nlinarith [mul_nonneg hε0 hg0]

/-- `2 ε cKappaInv ≤ 1` and `2 ε ≤ ζ_lo C_W`. -/
private theorem eps_letters {W : StageWindows} {A : Letters} {P : DesignParams} {ε : ℝ}
    (hW : W.Valid) (hE : EpsSmall W A P ε) :
    2 * ε * (cKappaInv W) ≤ 1 ∧ 2 * ε ≤ W.zetaLo * W.CW := by
  obtain ⟨hg2, hki⟩ := gauge_ge W A P
  have h2 := two_eps_gauge hE
  have hε0 := hE.1
  have hzl' : W.zetaLo⁻¹ ≤ letterGauge W A P := by
    have : (W.zetaLo⁻¹) ^ 2 ≤ letterGauge W A P := hki
    nlinarith [sq_nonneg (W.zetaLo⁻¹ - 1)]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (mul_nonneg zero_le_two hε0) (sub_nonneg.2 hki)]
  · have hz := hW.zetaLo_pos
    have hCW : 1 ≤ W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
    have h3 : 2 * ε * W.zetaLo⁻¹ ≤ 1 := by nlinarith
    have h4 : 2 * ε ≤ W.zetaLo := by
      have := mul_le_mul_of_nonneg_right h3 hz.le
      rw [one_mul, mul_assoc, inv_mul_cancel₀ hz.ne', mul_one] at this
      exact this
    nlinarith [hz.le]

end CoefficientControl

open TimeRegularity.CoefficientControl

/-- For `ε ≤ 1/2` the scales below stage `m` sum to at most twice the last one:
`Σ_{1 ≤ j < m} σ_j ≤ 2 σ_{m-1}`. -/
private theorem sigma_sum_le_two_sigma {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hSF : ScheduleFacts W P ε N1 k S.sigma)
    (hS : ReadoutFacts W P ε N1 k S) (hε : ε ≤ 1 / 2) (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ 2 * S.sigma (m - 1) := by
  have hK : TimeRegularity.StrainFrameControl.thmAA1Ksigma ε ≤ 2 := by
    unfold TimeRegularity.StrainFrameControl.thmAA1Ksigma
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  exact (TimeRegularity.StrainFrameControl.sigma_sum W P ε N1 k S hSF hS (by linarith) m hm).trans
    (mul_le_mul_of_nonneg_right hK (hS.sigma_pos _).le)

/-- Part A2 at stage `m` from the items, the standing hypotheses and the schedule facts. -/
private theorem CoefficientControl.of_relations (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (h : StdHypS W P B ε N1 k S)
    (hSF : ScheduleFacts W P ε N1 k S.sigma) (C' : ℕ → ℝ) (hC' : IsConstSeq C') (m : ℕ)
    (hm : 1 ≤ m) (hPi : PiItems W A P ε N1 k S C' m)
    (hcU : 0 ≤ A.cUnit) (hcQ : 0 ≤ A.cQ) (hCW : 0 ≤ W.CW) (hzetaSqNonneg : 0 ≤ (cZetaSq W))
    (hkappaInv0 : 0 ≤ (cKappaInv W)) (hBden0 : 0 < (cBden W)) (hGbelow0 : 0 ≤ cGbelow)
    (hzetaLo : 0 < W.zetaLo) (hzetaHi : 0 ≤ W.zetaHi) (hzetaSq0 : W.zetaHi ^ 2 ≤ (cZetaSq W))
    (hzeta1 : W.zetaHi ≤ (cZeta1 W)) (hBden : (cKappaInv W) * (cBden W) ≤ 1)
    (hB0 : (cBden W) ≤ W.zetaLo ^ 2) (hGbelow : 1 ≤ cGbelow * (1 - ε))
    (hN : 0 < N P N1 m) (hGam : S.Gam P N1 k m ≤ gaugePi P N1 m)
    (hbhat : S.sigma (m - 1) * W.zetaHi ≤ gaugePi P N1 m)
    (hc1 : W.zetaHi * cGbelow * S.sigma (m - 1) ≤ (cC1 W) * gaugePi P N1 m)
    (hahat0 : cGbelow * S.sigma (m - 1) ≤ W.zetaLo * gaugePi P N1 m)
    (hahat : W.zetaHi * cGbelow * (cKappaInv W) * S.sigma (m - 1) ≤ gaugePi P N1 m)
    (hGtilde : Real.sqrt (gaugePi P N1 m) * (cGbelow * S.sigma (m - 1) ^ 2) ≤ gaugePi P N1 m ^ 2) :
    CoefficientControl W P B N1 k S (StrainFrame.budgetConstA2 W A C') m := by
  have hS : ReadoutFacts W P ε N1 k S := h.facts
  have hε := h.eps_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε0 : 0 ≤ ε := h.eps_pos.le
  have hε1 : ε < 1 := by linarith
  have hgauge1 : 1 ≤ gaugePi P N1 m := TimeRegularity.StrainFrameControl.gaugePi_one_le hS hSF m hm
  have hgauge0 : 0 ≤ gaugePi P N1 m := zero_le_one.trans hgauge1
  have hC'0 : ∀ i, 0 ≤ C' i := fun i ↦ zero_le_one.trans (hC' i)
  let C : ℕ → ℝ := StrainFrame.budgetConstA2 W A C'
  have hC : IsConstSeq C := StrainFrame.isConstSeq_piConstOf _
  have hC0 : 1 ≤ C 0 := hC 0
  have hσ0 : 0 ≤ S.sigma (m - 1) := (hS.sigma_pos _).le
  have hσpos : 0 < S.sigma (m - 1) := hS.sigma_pos _
  obtain ⟨hPi1, hPi2, hPi3, hPi4, hPi5, hPi6, hPi7, hPi8⟩ := hPi
  have hσsum : ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ 2 * S.sigma (m - 1) :=
    sigma_sum_le_two_sigma hSF hS (by linarith) m hm
  have hσsumPi : ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ 2 * gaugePi P N1 m := by
    rcases Nat.lt_or_ge m 2 with hm1 | hm2
    · have : m = 1 := by omega
      subst this
      simp only [Finset.Ico_self, Finset.sum_empty]
      linarith
    · exact hσsum.trans (mul_le_mul_of_nonneg_left
          (TimeRegularity.StrainFrameControl.sigma_le_gauge hS m hm2) zero_le_two)
  have hbudget : P.Cpsi + W.CW * ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ gaugePi P N1 m := by
    have h1 := TimeRegularity.StrainFrameControl.size_budget hS hSF m hm
    have h2 : W.CW * ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ W.CW * (2 * S.sigma (m - 1)) :=
      mul_le_mul_of_nonneg_left hσsum hCW
    linarith
  have hCpsi : P.Cpsi ≤ gaugePi P N1 m := by
    have : 0 ≤ W.CW * ∑ j ∈ Finset.Ico 1 m, S.sigma j :=
      mul_nonneg hCW (Finset.sum_nonneg fun j _ ↦ (hS.sigma_pos j).le)
    linarith
  have hpsidot : ∀ t ∈ Ico (S.tIn m) S.Tstar, |S.psidot t| ≤ P.Cpsi :=
    fun t ht ↦ hS.psidot_bound (TimeRegularity.StrainFrameControl.Ico_subset hS hm ht)
  have hD : IsPiControlled (StrainFrame.strainConst W A C') (Q P m - 1) (S.tIn m) S.Tstar
      (S.Dbelow P N1 k m)
      (gaugePi P N1 m) (gaugePi P N1 m) := by
    refine StrainFrame.strainControl W A P N1 k S C' (StrainFrame.strainConst W A C') m
        hm hPi1 hPi3 hPi4
      (TimeRegularity.StrainFrameControl.psi_smooth hS m hm)
        (TimeRegularity.StrainFrameControl.psi_hasDeriv hS m hm) hpsidot
      (fun j hj hjm ↦ Omega_smooth hS hj (by omega))
      (fun j hj hjm ↦ TimeRegularity.StrainFrameControl.ramp_eq_one hS m j hj hjm) hC'0 hCW
          hcU hcQ hgauge1
      (fun j _ _ ↦ (hS.sigma_pos j).le) hσsumPi hbudget
      (StrainFrame.one_le_piConstOf
        (fun b ↦ C' (b + 1) * A.cQ ^ (b + 1) + 2 * StrainFrame.shearConst W A C' b) 0)
      (fun b hb _ ↦ ?_)
    exact StrainFrame.le_piConstOf
      (fun b ↦ C' (b + 1) * A.cQ ^ (b + 1) + 2 * StrainFrame.shearConst W A C' b) hb
  have hK0 : 0 ≤ Real.sqrt (gaugePi P N1 m) := Real.sqrt_nonneg _
  have hK2 : Real.sqrt (gaugePi P N1 m) ^ 2 ≤ gaugePi P N1 m := by rw [Real.sq_sqrt hgauge0]
  have hK1 : Real.sqrt (gaugePi P N1 m) ≤ gaugePi P N1 m := by cas
  have hframe : ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.M m t‖ ≤ Real.sqrt (gaugePi P N1 m) ∧
      ‖S.Minv m t‖ ≤ Real.sqrt (gaugePi P N1 m) := fun t ht ↦ frame_sqrt hS hSF m hm ht
  have hM : IsPiControlled (StrainFrame.budgetCM W A C') (Q P m - 1) (S.tIn m) S.Tstar (S.M m)
      (Real.sqrt (gaugePi P N1 m)) (gaugePi P N1 m) :=
    IsPiControlled.piOfLe
        (StrainFrame.frameControl hD (TimeRegularity.StrainFrameControl.frame_law hS m hm)
      (fun t ht ↦ (hframe t ht).1) hgauge0 (StrainFrame.strainConst_nonneg W A C')) (Nat.le_succ _)
  have hMinv : IsPiControlled (StrainFrame.budgetCM W A C') (Q P m - 1) (S.tIn m) S.Tstar (S.Minv m)
      (Real.sqrt (gaugePi P N1 m)) (gaugePi P N1 m) :=
    IsPiControlled.piOfLe
        (StrainFrame.frameInvControl hD (TimeRegularity.StrainFrameControl.frame_law hS m hm)
      (TimeRegularity.StrainFrameControl.frame_inv_id hS m hm) (fun t ht ↦ (hframe t ht).2) hgauge0
      (StrainFrame.strainConst_nonneg W A C')) (Nat.le_succ _)
  have hCM0 := StrainFrame.budgetCM_nonneg W A C'
  have hA0 : P.A0 = S.sigma 0 ^ 2 := by
    rw [hS.sigma_zero, DesignParams.sigma0, Real.sq_sqrt (zero_le_one.trans h.admissible.one_le_A0)]
  have hsq := sigmaSq_sum hS hSF hε1 hGbelow m hm
  have hAnn : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar, 0 ≤ S.Aamp P N1 j t :=
    fun j hj hjm t ht ↦ Aamp_nonneg hS (by linarith) hj hjm ht
  have hAsm : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ContDiffOn ℝ ∞ (S.Aamp P N1 j) (Ico (S.tIn m) S.Tstar) :=
    fun j hj hjm ↦ Aamp_smooth hS hzetaLo hj (by omega)
  have hramp : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar, S.ramp P N1 k j t = 1 :=
    fun j hj hjm ↦ TimeRegularity.StrainFrameControl.ramp_eq_one hS m j hj hjm
  have hG : IsPiControlled (StrainFrame.budgetCG A C') (Q P m) (S.tIn m) S.Tstar (S.Gbelow P N1 k m)
      (cGbelow * S.sigma (m - 1) ^ 2) (gaugePi P N1 m) :=
    Gbelow_raw W A P ε N1 k S C' m hPi3 hPi5 hAnn hramp hAsm hA0 hε0 hcU hcQ
      hC'0 hgauge0 hsq
  have hG0 : ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.Gbelow P N1 k m t‖ ≤
      cGbelow * S.sigma (m - 1) ^ 2 := by
    intro t ht
    refine (norm_Gbelow_le P N1 ε k S m t (fun j hj hjm ↦ ⟨hAnn j hj hjm t ht, ?_⟩)
      (fun j hj hjm ↦ hramp j hj hjm t ht) hA0 hε0).trans hsq
    have htB : t ∈ Ico (S.tB j) S.Tstar := by
      refine ⟨?_, ht.2⟩
      rw [hS.tB_eq_tIn_succ hj]
      exact (TimeRegularity.SizesZ2Closed.tIn_mono hS (by omega : 1 ≤ j + 1) hjm).trans ht.1
    exact (hS.A_over_sigma_sq hj htB).2
  have hCG0 := StrainFrame.budgetCG_nonneg A C' hC'0 hcU hcQ
  have hΩhat : IsPiControlled (StrainFrame.budgetCA A C') (Q P m) (S.tIn m) S.Tstar
      (S.OmegaHat P N1 m)
      (thetaStar P N1 W.CTheta m) (gaugePi P N1 m) := by
    refine OmegaHat W A P N1 S C' (StrainFrame.budgetCA A C') m hPi8
        (OmegaHat_smooth hS m hm)
      hgauge1 ?_ (fun b _ _ ↦ ?_)
    · unfold StrainFrame.budgetCA; nlinarith [hC'0 0, hcU, hcQ]
    · unfold StrainFrame.budgetCA; linarith
  have hΩhat0 : ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.OmegaHat P N1 m t‖ ≤
      thetaStar P N1 W.CTheta m := hPi8.1
  have hθ0 : 0 ≤ thetaStar P N1 W.CTheta m :=
    (norm_nonneg _).trans (hΩhat0 (S.tIn m) ⟨le_rfl, tIn_lt_Tstar hS hm⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact psidot A P N1 S C' C m hm hPi1 (TimeRegularity.StrainFrameControl.psi_smooth hS m hm)
      (TimeRegularity.StrainFrameControl.psi_hasDeriv hS m hm) hpsidot hCpsi hgauge1 hC0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb
        (by unfold StrainFrame.budgetDemandA2; exact le_max_left _ _))
  · exact ehat P N1 S C' C m hPi3 hgauge1 hC0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb
        (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, true_or, or_true]))
  · exact ramp P B N1 k S m hm h.admissible.eta_smooth h.holds.1 (hS.Gam_pos hm).le hGam
  · exact zetaSq W A P N1 k S C C' m hPi6 hC0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb
        (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, true_or, or_true]))
      hgauge0 hzetaSqNonneg hzetaSq0
  · exact zeta1 W A P N1 k S C C' m hPi6 hC0 hC'0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb
        (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, true_or, or_true]))
      hgauge0 hzetaHi hzeta1
  · exact Theta W A P N1 S C' C m hPi7 (Theta_smooth hS m hm) hgauge1 hC0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb (by
        unfold StrainFrame.budgetDemandA2 StrainFrame.budgetCA; simp only [le_max_iff]; right;
            right; left; linarith))
  · exact OmegaHat W A P N1 S C' C m hPi8 (OmegaHat_smooth hS m hm) hgauge1 hC0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb (by
        unfold StrainFrame.budgetDemandA2 StrainFrame.budgetCA; simp only [le_max_iff]; right;
            right; left; linarith))
  · exact Bamp W A P N1 k S C C' (StrainFrame.budgetCA A C') m hPi6 hΩhat hΩhat0 hC0 hC'0
      (StrainFrame.budgetCA_nonneg A C' hC'0 hcU hcQ)
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb
        (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, true_or, or_true]))
      hgauge0 hN hσpos hθ0 hkappaInv0 hBden0 hBden hzetaLo hB0
  · exact Gbelow W A P ε N1 k S C C' m hPi3 hPi5 hAnn hramp hAsm hA0 hε0 hcU hcQ hC'0
        hgauge0 hsq hC0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb (by
        unfold StrainFrame.budgetDemandA2 StrainFrame.budgetCG StrainFrame.budgetCA;
            simp only [le_max_iff, le_refl, true_or, or_true]))
  · exact c1 W A P N1 k S C C' (StrainFrame.budgetCG A C') m hPi6 hG hG0 hC0 hC'0 hCG0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb
        (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, true_or, or_true]))
      hgauge0 hzetaHi hGbelow0 hσ0 hc1
  · exact ahat W A P N1 k S C C' (StrainFrame.budgetCG A C') m hPi6.2.2.2.1
        hPi6.2.2.2.2.2 hG hG0
      (fun t ht ↦ (hPi6.1 t ht).1)
      (fun t ht ↦ (hS.zeta_polar hm ht).1) hσpos hgauge0 hzetaLo hzetaHi hGbelow0
        hkappaInv0 hC'0 hCG0
      hahat0 hahat hC0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb
        (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, true_or, or_true]))
  · exact bhat W A P N1 k S C C' m hPi6 hC0 hC'0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb
        (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, true_or, or_true]))
      hgauge0 hzetaHi hσ0 hbhat
  · exact Gtilde A P N1 k S C (StrainFrame.budgetCG A C') (StrainFrame.budgetCM W A C')
        (Real.sqrt (gaugePi P N1 m)) m
      hM (fun t ht ↦ (hframe t ht).1) hG hG0 hK0 hCG0 hCM0 hgauge0 hGtilde hC0
      (fun b hb _ ↦ StrainFrame.le_budgetConstA2 hb
        (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, true_or, or_true]))
  · refine Cop P N1 S C (StrainFrame.budgetCM W A C') m (Real.sqrt (gaugePi P N1 m)) hMinv
        hK0 hK2 hgauge0 hC
      (fun b ↦ ?_)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; unfold thmAA2CopConst; rw [StrainFrame.convSeq_budgetCM_zero]; exact hC0
    · exact StrainFrame.le_budgetConstA2 hb
          (by unfold StrainFrame.budgetDemandA2 thmAA2CopConst; simp only [le_max_iff,
               le_refl, true_or, or_true])
  · have hp : ‖S.p m‖ ≤ 1 := by
      rw [(hS.loop.1 m hm).2.2.2, Skeleton.StageAux.Stage1Basics.norm_unitAt]
    refine Cp_of_frame P N1 S C (StrainFrame.budgetCM W A C') m
        (Real.sqrt (gaugePi P N1 m)) hMinv hp hK0 hK2
      hgauge0 hC (fun b ↦ ?_)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; rw [StrainFrame.convSeq_budgetCM_zero]; exact hC0
    · exact StrainFrame.le_budgetConstA2 hb
          (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, true_or, or_true])
  · refine e1 P N1 S C (StrainFrame.budgetCM W A C') m (Real.sqrt (gaugePi P N1 m)) hMinv
        hK0 hK1 hgauge0 hC
      (fun b ↦ ?_)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; rw [StrainFrame.budgetCM_zero]; exact hC0
    · exact StrainFrame.le_budgetConstA2 hb
          (by unfold StrainFrame.budgetDemandA2; simp only [le_max_iff, le_refl, or_true])

open Letters in
/-- Part A2 of Theorem A at stage `m`, from the items of Proposition 4.20, with constants
`StrainFrame.budgetConstA2 W A C'`. -/
theorem CoefficientControl.proof (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (h : StdHypS W P B ε N1 k S)
    (hSF : ScheduleFacts W P ε N1 k S.sigma) (hA : Valid A) (hEps : EpsSmall W A P ε) (C' : ℕ → ℝ)
    (hC' : IsConstSeq C') (m : ℕ) (hm : 1 ≤ m) (hPi : PiItems W A P ε N1 k S C' m) :
    CoefficientControl W P B N1 k S (StrainFrame.budgetConstA2 W A C') m := by
  have hS : ReadoutFacts W P ε N1 k S := h.facts
  have hW := h.valid
  have hε := h.eps_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hzetaHi : 0 ≤ W.zetaHi := by linarith [hW.zetaHi_gt]
  have hzlo := hW.zetaLo_pos
  have hCW : 0 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  obtain ⟨hεKI, hεzl⟩ := eps_letters hW hEps
  have hGb : cGbelow = 2 := rfl
  have hC1 : (cC1 W) = 2 * W.zetaHi := rfl
  have hKI : (cKappaInv W) = (W.zetaLo⁻¹) ^ 2 := rfl
  have hBden : (cBden W) ≤ W.zetaLo ^ 2 := le_rfl
  have hBden' : (cKappaInv W) * (cBden W) ≤ 1 := by
    change (W.zetaLo⁻¹) ^ 2 * W.zetaLo ^ 2 ≤ 1
    rw [← mul_pow, inv_mul_cancel₀ hzlo.ne', one_pow]
  have hcG0 : 0 ≤ cGbelow := by rw [hGb]; exact zero_le_two
  have hcKI0 : 0 ≤ (cKappaInv W) := by rw [hKI]; exact sq_nonneg _
  have hcZ0 : 0 ≤ (cZetaSq W) := sq_nonneg _
  have hcBden : 0 < (cBden W) := pow_pos hzlo 2
  obtain ⟨hone, hN, hGam, _⟩ := (TimeRegularity.StrainFrameControl.S8 hS hSF m).2.2.2.2.2.2.2
  have hgauge1 : 1 ≤ gaugePi P N1 m := TimeRegularity.StrainFrameControl.gaugePi_one_le hS hSF m hm
  have hgauge0 : 0 ≤ gaugePi P N1 m := zero_le_one.trans hgauge1
  have hsigPi : S.sigma (m - 1) ≤ gaugePi P N1 m :=
    sigma_le_gaugePi_all hS hSF hW (by linarith) m hm
  have hsig2 : S.sigma (m - 1) ^ 2 ≤ ε * gaugePi P N1 m :=
    sigmaSq_le hS hSF h.admissible m hm
  have hZσ : W.zetaHi * S.sigma (m - 1) ≤ ε * gaugePi P N1 m :=
    zetaHi_sigma_le hS hSF m hm (hone hm).1
  have hCσ : W.CW * S.sigma (m - 1) ≤ ε * gaugePi P N1 m := CW_sigma_le hS hSF m hm
  have hepsPi : ε * gaugePi P N1 m ≤ gaugePi P N1 m := by nlinarith
  have hc1 : W.zetaHi * cGbelow * S.sigma (m - 1) ≤ (cC1 W) * gaugePi P N1 m := by
    rw [hGb, hC1]
    have := mul_le_mul_of_nonneg_left hsigPi (mul_nonneg zero_le_two hzetaHi)
    calc W.zetaHi * 2 * S.sigma (m - 1) = 2 * W.zetaHi * S.sigma (m - 1) := by ring
      _ ≤ 2 * W.zetaHi * gaugePi P N1 m := this
  have hbhat : S.sigma (m - 1) * W.zetaHi ≤ gaugePi P N1 m := by linarith
  have hahat0 : cGbelow * S.sigma (m - 1) ≤ W.zetaLo * gaugePi P N1 m := by
    rw [hGb]
    have h1 : W.CW * (2 * S.sigma (m - 1)) ≤ 2 * ε * gaugePi P N1 m := by nlinarith
    have h2 : 2 * ε * gaugePi P N1 m ≤ W.CW * (W.zetaLo * gaugePi P N1 m) := by nlinarith
    exact le_of_mul_le_mul_left (h1.trans h2) hCW
  have hahat : W.zetaHi * cGbelow * (cKappaInv W) * S.sigma (m - 1) ≤ gaugePi P N1 m := by
    rw [hGb]
    have h1 : W.zetaHi * 2 * (cKappaInv W) * S.sigma (m - 1) =
        (2 * (cKappaInv W)) * (W.zetaHi * S.sigma (m - 1)) := by
      linarith
    have h2 : (2 * (cKappaInv W)) * (W.zetaHi * S.sigma (m - 1)) ≤
        (2 * (cKappaInv W)) * (ε * gaugePi P N1 m) :=
      mul_le_mul_of_nonneg_left hZσ (mul_nonneg zero_le_two hcKI0)
    have h3 : (2 * (cKappaInv W)) * (ε * gaugePi P N1 m) =
        (2 * ε * (cKappaInv W)) * gaugePi P N1 m := by ring
    have h4 : (2 * ε * (cKappaInv W)) * gaugePi P N1 m ≤ 1 * gaugePi P N1 m :=
      mul_le_mul_of_nonneg_right hεKI hgauge0
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt (gaugePi P N1 m) := by cas
  have hsq2 : Real.sqrt (gaugePi P N1 m) ^ 2 = gaugePi P N1 m := Real.sq_sqrt hgauge0
  have hsqrtPi : Real.sqrt (gaugePi P N1 m) ≤ gaugePi P N1 m := by nlinarith
  have hGtilde : Real.sqrt (gaugePi P N1 m) * (cGbelow * S.sigma (m - 1) ^ 2) ≤
      gaugePi P N1 m ^ 2 := by
    rw [hGb]
    have hs0 : 0 ≤ Real.sqrt (gaugePi P N1 m) := Real.sqrt_nonneg _
    have h1 : Real.sqrt (gaugePi P N1 m) * (2 * S.sigma (m - 1) ^ 2)
        ≤ Real.sqrt (gaugePi P N1 m) * (2 * (ε * gaugePi P N1 m)) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0
    have h3 : (2 * ε) * (Real.sqrt (gaugePi P N1 m) * gaugePi P N1 m)
        ≤ 1 * (gaugePi P N1 m * gaugePi P N1 m) := by
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hsqrtPi hgauge0) ?_ zero_le_one
      exact mul_nonneg hs0 hgauge0
    nlinarith
  have hGam' : S.Gam P N1 k m ≤ gaugePi P N1 m := hGam m hm le_rfl
  refine of_relations W A P B ε N1 k S h hSF C' hC' m hm hPi hA.cUnit_pos.le
      hA.cQ_pos.le hCW.le
    hcZ0 hcKI0 hcBden hcG0 hzlo hzetaHi ?_ ?_ hBden' hBden ?_ (hN m le_rfl) hGam'
      hbhat hc1 hahat0
    hahat hGtilde
  · exact le_rfl
  · exact le_rfl
  · rw [hGb]; linarith

end AffineCore.TimeRegularity
