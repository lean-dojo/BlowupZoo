/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

public import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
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
# Windows for the coefficient `a` of the newest layer

On the readout, the coefficient of layer `m` is `calG / (N_m ‖ζ_m‖)`, where `calG` sums the ramped
amplitudes of the layers below times the sine of the angle to layer `m`. `calG` splits into the term
of the previous layer, `(1 + epsA) σ_{m-1}^2 sin ϑ_m`, and the old part `calGold`, and bounds on
`epsA`, on `kappa = |ζ_m| sin ϑ_m` and on `calGold` give two-sided windows for `a` (`acoef_window`,
`acoef_pos_and_le`) and for `calG` (`calG_window`, `calG_window_cone`, `calG_pos_and_le`).

`acoef_eq_calG_div` and `familyReadout_acoef_eq_calG` supply the formula `a = calG / (N ‖ζ‖)` on the
readout and on each member of the landing family.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerAcoefWindow

open SkeletonReadout AffineCore.StageAnalysis SteerSystemBridge ReadoutAlong

/-- With the previous ramp at `1` and `e^{rho_m} = χ`, the coefficient of layer `m` is
`((1 + epsA) σ_{m-1}^2 (kappa / χ) + calGold) / (N_m χ)`, where `χ = ‖ζ_m‖`. -/
private theorem acoef_split {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {t : ℝ} (hm : 1 ≤ m) (hσ : S.sigma (m - 1) ≠ 0)
    (hacoef : S.acoef P N1 k m t = S.calG P N1 k m t / (N P N1 m * ‖S.zeta m t‖))
    (hramp : S.ramp P N1 k (m - 1) t = 1) (hrho : Real.exp (S.rho m t) = chi S m t)
    :
    S.acoef P N1 k m t =
      ((1 + epsA P N1 S m t) * S.sigma (m - 1) ^ 2 * (kappa S m t / chi S m t) +
        calGold P N1 k S m t) / (N P N1 m * chi S m t) := by
  have hχ : chi S m t ≠ 0 := by aesop
  have hsplit : S.calG P N1 k m t = calGold P N1 k S m t +
      S.ramp P N1 k (m - 1) t * S.Aamp P N1 (m - 1) t * Real.sin (S.thetaPair (m - 1) m t) := by
    unfold SkeletonReadout.calG calGold
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ]
    simp
  have hθ : S.thetaPair (m - 1) m t = S.vartheta m t := rfl
  have hζ : ‖S.zeta m t‖ = chi S m t := rfl
  have hA : S.Aamp P N1 (m - 1) t = (1 + epsA P N1 S m t) * S.sigma (m - 1) ^ 2 := by
    unfold epsA; field_simp; ring
  have hsin : Real.sin (S.vartheta m t) = kappa S m t / chi S m t := by
    unfold kappa; rw [hrho]; field_simp
  rw [hacoef, hsplit, hramp, hθ, hζ, hA, hsin, one_mul]
  ring

/-- A two-sided window for the coefficient of layer `m`. If `|epsA| ≤ a' ≤ 1/2`, kappa lies in
`[(1 - κ') sinTilt, sinTilt]` with `κ' ≤ 1/2` and `|calGold| ≤ G`, then `a` lies between
`((1 - a')(1 - κ') σ_{m-1}^2 sinTilt / χ - G) / (N_m χ)` and
`((1 + a') σ_{m-1}^2 sinTilt / χ + G) / (N_m χ)`. -/
private theorem acoef_window {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {t : ℝ} {a' κ' G : ℝ} (hm : 1 ≤ m) (hσ : S.sigma (m - 1) ≠ 0) (hN : 0 < N P N1 m)
    (hacoef : S.acoef P N1 k m t = S.calG P N1 k m t / (N P N1 m * ‖S.zeta m t‖))
    (hramp : S.ramp P N1 k (m - 1) t = 1) (hrho : Real.exp (S.rho m t) = chi S m t)
    (hχ : 0 < chi S m t) (hεA : |epsA P N1 S m t| ≤ a') (ha' : a' ≤ 1 / 2)
    (hκ₀ : 0 < sinTilt P N1 k S m) (hκlo : (1 - κ') * sinTilt P N1 k S m ≤ kappa S m t)
    (hκhi : kappa S m t ≤ sinTilt P N1 k S m) (hκ' : κ' ≤ 1 / 2) (hG : |calGold P N1 k S m t| ≤ G) :
    ((1 - a') * (1 - κ') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t - G) /
        (N P N1 m * chi S m t) ≤ S.acoef P N1 k m t ∧
      S.acoef P N1 k m t ≤
        ((1 + a') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t + G) /
          (N P N1 m * chi S m t) := by
  rw [acoef_split hm hσ hacoef hramp hrho]
  have hden : 0 < N P N1 m * chi S m t := mul_pos hN hχ
  have hσ2 : 0 < S.sigma (m - 1) ^ 2 := by positivity
  obtain ⟨hεlo, hεhi⟩ := abs_le.1 hεA
  obtain ⟨hGlo, hGhi⟩ := abs_le.1 hG
  have hκpos : 0 ≤ kappa S m t := le_trans (mul_nonneg (by linarith) hκ₀.le) hκlo
  have hinv : 0 ≤ (chi S m t)⁻¹ := inv_nonneg.2 hχ.le
  constructor
  · apply div_le_div_of_nonneg_right _ hden.le
    have hprod : ((1 - a') * S.sigma (m - 1) ^ 2) * ((1 - κ') * sinTilt P N1 k S m) ≤
        ((1 + epsA P N1 S m t) * S.sigma (m - 1) ^ 2) * kappa S m t :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hσ2.le) hκlo
        (mul_nonneg (by linarith) hκ₀.le) (mul_nonneg (by linarith) hσ2.le)
    have h1 := mul_le_mul_of_nonneg_right hprod hinv
    have e1 : (1 - a') * (1 - κ') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t =
        ((1 - a') * S.sigma (m - 1) ^ 2) * ((1 - κ') * sinTilt P N1 k S m) * (chi S m t)⁻¹ := by
      ring
    have e2 : (1 + epsA P N1 S m t) * S.sigma (m - 1) ^ 2 * (kappa S m t / chi S m t) =
        ((1 + epsA P N1 S m t) * S.sigma (m - 1) ^ 2) * kappa S m t * (chi S m t)⁻¹ := by ring
    rw [e1, e2]
    linarith
  · apply div_le_div_of_nonneg_right _ hden.le
    have hprod : ((1 + epsA P N1 S m t) * S.sigma (m - 1) ^ 2) * kappa S m t ≤
        ((1 + a') * S.sigma (m - 1) ^ 2) * sinTilt P N1 k S m :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hσ2.le) hκhi hκpos
        (mul_nonneg (by linarith) hσ2.le)
    have h1 := mul_le_mul_of_nonneg_right hprod hinv
    have e1 : (1 + a') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t =
        ((1 + a') * S.sigma (m - 1) ^ 2) * sinTilt P N1 k S m * (chi S m t)⁻¹ := by rfl
    have e2 : (1 + epsA P N1 S m t) * S.sigma (m - 1) ^ 2 * (kappa S m t / chi S m t) =
        ((1 + epsA P N1 S m t) * S.sigma (m - 1) ^ 2) * kappa S m t * (chi S m t)⁻¹ := by ring
    rw [e1, e2]
    linarith

/-- With the ramps of the old layers at `1`, `calGold` is the plain sum of
`Aamp_i sin(thetaPair i m)` over `i < m - 1`. -/
theorem calGold_eq_sum {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {t : ℝ} (hramps : ∀ i : ℕ, 1 ≤ i → i ≤ m - 2 → S.ramp P N1 k i t = 1) :
    calGold P N1 k S m t =
      ∑ i ∈ Finset.range (m - 1), S.Aamp P N1 i t * Real.sin (S.thetaPair i m t) := by
  unfold calGold
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have him : i < m - 1 := Finset.mem_range.1 hi
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have : S.ramp P N1 k 0 t = 1 := by unfold SkeletonReadout.ramp; simp
    rw [this, one_mul]
  · rw [hramps i hpos (by omega), one_mul]

/-- Positivity and a ceiling for the coefficient of layer `m` in the steer. With the window
hypotheses of `acoef_window`, the chart length within a factor `2` of `chiOne ∈ [1/2, 3/2]`, the old
part `|calGold| ≤ kOld εs σ_{m-1}^2 s_m` and `20 kOld εs ≤ 1`, the coefficient is positive and at
most `13 σ_{m-1}^2 sinTilt / (N_m chiOne)`. -/
theorem acoef_pos_and_le {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {t : ℝ} {a' κ' kOld εs : ℝ} (hm : 1 ≤ m) (hσ : S.sigma (m - 1) ≠ 0) (hN : 0 < N P N1 m)
    (hacoef : S.acoef P N1 k m t = S.calG P N1 k m t / (N P N1 m * ‖S.zeta m t‖))
    (hramp : S.ramp P N1 k (m - 1) t = 1) (hrho : Real.exp (S.rho m t) = chi S m t)
    (hεA : |epsA P N1 S m t| ≤ a') (ha' : a' ≤ 1 / 2)
    (hκ₀ : 0 < sinTilt P N1 k S m) (hκlo : (1 - κ') * sinTilt P N1 k S m ≤ kappa S m t)
    (hκhi : kappa S m t ≤ sinTilt P N1 k S m) (hκ' : κ' ≤ 1 / 2)
    (hχlo : chiOne S m / 2 ≤ chi S m t) (hχhi : chi S m t ≤ 2 * chiOne S m)
    (hχ₁lo : 1 / 2 ≤ chiOne S m) (hχ₁hi : chiOne S m ≤ 3 / 2)
    (hG : |calGold P N1 k S m t| ≤ kOld * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m)
    (hs0 : 0 ≤ S.sTilt P N1 k m) (hs : S.sTilt P N1 k m ≤ Real.pi / 2)
    (hkOld : 0 ≤ kOld * εs) (hsmall : 20 * kOld * εs ≤ 1) :
    0 < S.acoef P N1 k m t ∧
      S.acoef P N1 k m t ≤
        13 * (S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m) / (N P N1 m * chiOne S m) := by
  set X := S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m with hX
  have hχ₁ : 0 < chiOne S m := by linarith
  have hχ : 0 < chi S m t := by linarith
  have hσ2 : 0 < S.sigma (m - 1) ^ 2 := by positivity
  have hXpos : 0 < X := mul_pos hσ2 hκ₀
  obtain ⟨hlo, hhi⟩ := acoef_window hm hσ hN hacoef hramp hrho hχ hεA ha' hκ₀ hκlo hκhi hκ' hG
  have hden : 0 < N P N1 m * chi S m t := mul_pos hN hχ
  have hsin : S.sTilt P N1 k m ≤ Real.pi / 2 * sinTilt P N1 k S m := by
    have h := Real.mul_le_sin hs0 hs
    have e : Real.pi / 2 * (2 / Real.pi * S.sTilt P N1 k m) = S.sTilt P N1 k m := by grind
    calc S.sTilt P N1 k m = Real.pi / 2 * (2 / Real.pi * S.sTilt P N1 k m) := e.symm
      _ ≤ Real.pi / 2 * Real.sin (S.sTilt P N1 k m) := mul_le_mul_of_nonneg_left h (by positivity)
  have hGX : kOld * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m < X / 12 := by
    have h1 : kOld * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m ≤
        kOld * εs * S.sigma (m - 1) ^ 2 * (Real.pi / 2 * sinTilt P N1 k S m) :=
      mul_le_mul_of_nonneg_left hsin (by positivity)
    have h2 : kOld * εs * S.sigma (m - 1) ^ 2 * (Real.pi / 2 * sinTilt P N1 k S m) =
        (kOld * εs * (Real.pi / 2)) * X := by rw [hX]; ring
    have h3 : kOld * εs * (Real.pi / 2) < 1 / 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h4 : (kOld * εs * (Real.pi / 2)) * X < (1 / 12) * X := mul_lt_mul_of_pos_right h3 hXpos
    linarith
  constructor
  · refine lt_of_lt_of_le (div_pos ?_ hden) hlo
    have h14 : (1 : ℝ) / 4 ≤ (1 - a') * (1 - κ') := by nlinarith
    have hfloor : X / 12 ≤
        (1 - a') * (1 - κ') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t := by
      have e : (1 - a') * (1 - κ') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t =
          (1 - a') * (1 - κ') * X / chi S m t := by rw [hX]; ring
      rw [e, div_le_div_iff₀ (by norm_num) hχ]
      nlinarith
    linarith
  · refine hhi.trans ?_
    have h1 : (1 + a') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t ≤
        3 * X / chiOne S m := by
      have e : (1 + a') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t =
          (1 + a') * X / chi S m t := by rw [hX]; ring
      rw [e, div_le_div_iff₀ hχ hχ₁]
      have h3 : (1 + a') * chiOne S m ≤ 3 * chi S m t := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hXpos.le
      calc (1 + a') * X * chiOne S m = X * ((1 + a') * chiOne S m) := by ring
        _ ≤ X * (3 * chi S m t) := h4
        _ = 3 * X * chi S m t := by ring
    have h2 : kOld * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m ≤ (1 / 4) * X / chiOne S m := by
      refine hGX.le.trans ?_
      rw [div_le_div_iff₀ (by norm_num) hχ₁]
      have h6 : chiOne S m ≤ 3 := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 hXpos.le
      calc X * chiOne S m ≤ X * 3 := h7
        _ = 1 / 4 * X * 12 := by ring
    have hnum : (1 + a') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t +
        kOld * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m ≤ (13 / 4) * X / chiOne S m := by grind
    calc ((1 + a') * S.sigma (m - 1) ^ 2 * sinTilt P N1 k S m / chi S m t +
          kOld * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m) / (N P N1 m * chi S m t)
        ≤ (13 / 4) * X / chiOne S m / (N P N1 m * chi S m t) :=
          div_le_div_of_nonneg_right hnum hden.le
      _ ≤ 13 * X / (N P N1 m * chiOne S m) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (mul_pos hN hχ₁)]
          have hq : (1 : ℝ) / 4 ≤ chi S m t := by linarith
          have hc : 0 ≤ 13 * X * (chiOne S m * N P N1 m) := by positivity
          have h5 := mul_le_mul_of_nonneg_left hq hc
          calc 13 / 4 * X * (N P N1 m * chiOne S m)
              = 13 * X * (chiOne S m * N P N1 m) * (1 / 4) := by ring
            _ ≤ 13 * X * (chiOne S m * N P N1 m) * chi S m t := h5
            _ = 13 * X * (chiOne S m * (N P N1 m * chi S m t)) := by ring

/-- With the previous ramp at `1`, `calG = calGold + Aamp_{q-1} sin ϑ_q`. -/
private theorem calG_split {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {q : ℕ}
    {t : ℝ} (hq : 1 ≤ q) (hramp : S.ramp P N1 k (q - 1) t = 1) :
    S.calG P N1 k q t =
      calGold P N1 k S q t + S.Aamp P N1 (q - 1) t * Real.sin (S.vartheta q t) := by
  have hsplit : S.calG P N1 k q t = calGold P N1 k S q t +
      S.ramp P N1 k (q - 1) t * S.Aamp P N1 (q - 1) t * Real.sin (S.thetaPair (q - 1) q t) := by
    unfold SkeletonReadout.calG calGold
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ]
    simp
  rw [hsplit, hramp, one_mul]
  rfl

/-- With the old ramps at `1`, `|calGold| ≤ |A0| + Σ_{1 ≤ i < q-1} |Aamp_i|`. -/
private theorem abs_calGold_le {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {q : ℕ}
    {t : ℝ} (hramps : ∀ i : ℕ, 1 ≤ i → i ≤ q - 2 → S.ramp P N1 k i t = 1) :
    |calGold P N1 k S q t| ≤ |P.A0| + ∑ i ∈ Finset.Ico 1 (q - 1), |S.Aamp P N1 i t| := by
  rw [calGold_eq_sum hramps]
  rcases Nat.lt_or_ge (q - 1) 1 with h0 | h1
  · have : q - 1 = 0 := by omega
    rw [this]; simp
  · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) h1,
      Finset.sum_Ico_succ_top (Nat.zero_le 0), Finset.Ico_self, Finset.sum_empty, zero_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ ↦ ?_))))
    · unfold SkeletonReadout.Aamp
      rw [ite_eq_left rfl, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- A two-sided window for `calG` from a window `[aLo, aHi] σ_{q-1}^2` on the previous amplitude, a
window `[sLo, sHi]` on `sin ϑ_q` and a bound `T` on `|calGold|`. -/
private theorem calG_window {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {q : ℕ}
    {t : ℝ}
    (hq : 1 ≤ q) (hramp : S.ramp P N1 k (q - 1) t = 1) {aLo aHi sLo sHi T : ℝ} (haLo : 0 ≤ aLo)
    (hsLo : 0 ≤ sLo)
    (hAlo : aLo * S.sigma (q - 1) ^ 2 ≤ S.Aamp P N1 (q - 1) t)
    (hAhi : S.Aamp P N1 (q - 1) t ≤ aHi * S.sigma (q - 1) ^ 2)
    (hslo : sLo ≤ Real.sin (S.vartheta q t)) (hshi : Real.sin (S.vartheta q t) ≤ sHi)
    (hT : |calGold P N1 k S q t| ≤ T) :
    aLo * S.sigma (q - 1) ^ 2 * sLo - T ≤ S.calG P N1 k q t ∧
      S.calG P N1 k q t ≤ aHi * S.sigma (q - 1) ^ 2 * sHi + T := by
  rw [calG_split hq hramp]
  obtain ⟨hTlo, hThi⟩ := abs_le.1 hT
  have hA0 : 0 ≤ aLo * S.sigma (q - 1) ^ 2 := mul_nonneg haLo (sq_nonneg _)
  have hApos : 0 ≤ S.Aamp P N1 (q - 1) t := hA0.trans hAlo
  have h1 : aLo * S.sigma (q - 1) ^ 2 * sLo ≤ S.Aamp P N1 (q - 1) t * Real.sin (S.vartheta q t) :=
    mul_le_mul hAlo hslo hsLo hApos
  have h2 : S.Aamp P N1 (q - 1) t * Real.sin (S.vartheta q t) ≤ aHi * S.sigma (q - 1) ^ 2 * sHi :=
    mul_le_mul hAhi hshi (hsLo.trans hslo) (hApos.trans hAhi)
  constructor <;> linarith

/-- The window for `calG` when the tilt `ϑ_q` lies in the cone `[ϑlo s_q, ϑhi s_q]` around the
scheduled tilt `s_q`, the previous amplitude is within `kA εs` of `σ_{q-1}^2`, and the old tail is
at most `kT εs σ_{q-1}^2 sin s_q`. The window is a multiple of `σ_{q-1}^2 sin s_q` on each side. -/
private theorem calG_window_cone {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {q : ℕ} {t : ℝ} (hq : 1 ≤ q) (hramps : ∀ i : ℕ, 1 ≤ i → i ≤ q - 1 → S.ramp P N1 k i t = 1)
    {kA ϑlo ϑhi kT εs : ℝ} (hkA : kA * εs ≤ 1) (hϑlo : 0 ≤ ϑlo)
    (hs0 : 0 < S.sTilt P N1 k q) (hsπ : S.sTilt P N1 k q ≤ Real.pi / 2)
    (hsinc : S.sTilt P N1 k q ≤ (1 + εs) * Real.sin (S.sTilt P N1 k q))
    (hAlo : (1 - kA * εs) * S.sigma (q - 1) ^ 2 ≤ S.Aamp P N1 (q - 1) t)
    (hAhi : S.Aamp P N1 (q - 1) t ≤ (1 + kA * εs) * S.sigma (q - 1) ^ 2)
    (hclo : ϑlo * S.sTilt P N1 k q ≤ S.vartheta q t)
    (hchi : S.vartheta q t ≤ ϑhi * S.sTilt P N1 k q)
    (hcπ : ϑhi * S.sTilt P N1 k q ≤ Real.pi / 2)
    (htail : |P.A0| + ∑ i ∈ Finset.Ico 1 (q - 1), |S.Aamp P N1 i t| ≤
      kT * εs * S.sigma (q - 1) ^ 2 * Real.sin (S.sTilt P N1 k q)) :
    ((1 - kA * εs) * ϑlo * (1 - (ϑhi * S.sTilt P N1 k q) ^ 2 / 6) - kT * εs) *
        S.sigma (q - 1) ^ 2 * Real.sin (S.sTilt P N1 k q) ≤ S.calG P N1 k q t ∧
      S.calG P N1 k q t ≤ ((1 + kA * εs) * ϑhi * (1 + εs) + kT * εs) * S.sigma (q - 1) ^ 2 *
        Real.sin (S.sTilt P N1 k q) := by
  set s := S.sTilt P N1 k q
  set σ2 := S.sigma (q - 1) ^ 2
  have hsin0 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hϑ0 : 0 ≤ S.vartheta q t := le_trans (mul_nonneg hϑlo hs0.le) hclo
  have hϑhi0 : 0 ≤ ϑhi := by nlinarith
  have hfac1 : (ϑhi * s) ^ 2 / 6 ≤ 1 := by
    have : (ϑhi * s) ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ (mul_nonneg hϑhi0 hs0.le) hcπ 2
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hfac0 : 0 ≤ 1 - (ϑhi * s) ^ 2 / 6 := by linarith
  have hslo : ϑlo * (1 - (ϑhi * s) ^ 2 / 6) * Real.sin s ≤ Real.sin (S.vartheta q t) := by
    have h1 := Real.sin_ge_sub_cube hϑ0
    have h2 : Real.sin s ≤ s := Real.sin_le hs0.le
    have h3 : S.vartheta q t ^ 2 ≤ (ϑhi * s) ^ 2 := pow_le_pow_left₀ hϑ0 hchi 2
    have h4 : S.vartheta q t * (1 - (ϑhi * s) ^ 2 / 6) ≤
        S.vartheta q t - S.vartheta q t ^ 3 / 6 := by nlinarith
    have h5 : ϑlo * s * (1 - (ϑhi * s) ^ 2 / 6) ≤ S.vartheta q t * (1 - (ϑhi * s) ^ 2 / 6) :=
      mul_le_mul_of_nonneg_right hclo hfac0
    have h6 : ϑlo * Real.sin s * (1 - (ϑhi * s) ^ 2 / 6) ≤ ϑlo * s * (1 - (ϑhi * s) ^ 2 / 6) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hϑlo) hfac0
    calc ϑlo * (1 - (ϑhi * s) ^ 2 / 6) * Real.sin s
        = ϑlo * Real.sin s * (1 - (ϑhi * s) ^ 2 / 6) := by ring
      _ ≤ _ := h6.trans (h5.trans (h4.trans h1))
  have hshi : Real.sin (S.vartheta q t) ≤ ϑhi * (1 + εs) * Real.sin s := by
    have h1 : Real.sin (S.vartheta q t) ≤ S.vartheta q t := Real.sin_le hϑ0
    have h2 : ϑhi * s ≤ ϑhi * ((1 + εs) * Real.sin s) := mul_le_mul_of_nonneg_left hsinc hϑhi0
    linarith [h1, hchi, h2]
  have hT : |calGold P N1 k S q t| ≤ kT * εs * σ2 * Real.sin s :=
    (abs_calGold_le (fun i hi1 hi2 ↦ hramps i hi1 (by omega))).trans htail
  have hpar : S.ramp P N1 k (q - 1) t = 1 := by
    rcases Nat.lt_or_ge q 2 with h | h
    · have h0 : q - 1 = 0 := by omega
      rw [h0]; unfold SkeletonReadout.ramp; simp
    · exact hramps (q - 1) (by omega) le_rfl
  obtain ⟨hlo, hhi⟩ := calG_window hq hpar (by linarith)
    (mul_nonneg (mul_nonneg hϑlo hfac0) hsin0.le) hAlo hAhi hslo hshi hT
  constructor
  · have e : ((1 - kA * εs) * ϑlo * (1 - (ϑhi * s) ^ 2 / 6) - kT * εs) * σ2 * Real.sin s =
        (1 - kA * εs) * σ2 * (ϑlo * (1 - (ϑhi * s) ^ 2 / 6) * Real.sin s) -
          kT * εs * σ2 * Real.sin s := by ring
    rw [e]; exact hlo
  · have e : ((1 + kA * εs) * ϑhi * (1 + εs) + kT * εs) * σ2 * Real.sin s =
        (1 + kA * εs) * σ2 * (ϑhi * (1 + εs) * Real.sin s) + kT * εs * σ2 * Real.sin s := by ring
    rw [e]; exact hhi

/-- Under the cone hypotheses of `calG_window_cone`, with `Gam_q = σ_{q-1} sin s_q`, a positive
lower factor and an upper factor at most `1 + K εs`, `calG` is positive and at most
`(1 + K εs) σ_{q-1} Gam_q`. -/
theorem calG_pos_and_le {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {q : ℕ}
    {t : ℝ} (hq : 1 ≤ q) (hramps : ∀ i : ℕ, 1 ≤ i → i ≤ q - 1 → S.ramp P N1 k i t = 1)
    {kA ϑlo ϑhi kT εs K : ℝ} (hkA : kA * εs ≤ 1) (hϑlo : 0 ≤ ϑlo)
    (hs0 : 0 < S.sTilt P N1 k q) (hsπ : S.sTilt P N1 k q ≤ Real.pi / 2)
    (hsinc : S.sTilt P N1 k q ≤ (1 + εs) * Real.sin (S.sTilt P N1 k q))
    (hσ : 0 < S.sigma (q - 1))
    (hGam : S.Gam P N1 k q = S.sigma (q - 1) * Real.sin (S.sTilt P N1 k q))
    (hAlo : (1 - kA * εs) * S.sigma (q - 1) ^ 2 ≤ S.Aamp P N1 (q - 1) t)
    (hAhi : S.Aamp P N1 (q - 1) t ≤ (1 + kA * εs) * S.sigma (q - 1) ^ 2)
    (hclo : ϑlo * S.sTilt P N1 k q ≤ S.vartheta q t)
    (hchi : S.vartheta q t ≤ ϑhi * S.sTilt P N1 k q)
    (hcπ : ϑhi * S.sTilt P N1 k q ≤ Real.pi / 2)
    (htail : |P.A0| + ∑ i ∈ Finset.Ico 1 (q - 1), |S.Aamp P N1 i t| ≤
      kT * εs * S.sigma (q - 1) ^ 2 * Real.sin (S.sTilt P N1 k q))
    (hdom : (1 + kA * εs) * ϑhi * (1 + εs) + kT * εs ≤ 1 + K * εs)
    (hpos : kT * εs < (1 - kA * εs) * ϑlo * (1 - (ϑhi * S.sTilt P N1 k q) ^ 2 / 6)) :
    0 < S.calG P N1 k q t ∧
      S.calG P N1 k q t ≤ (1 + K * εs) * S.sigma (q - 1) * S.Gam P N1 k q := by
  obtain ⟨hlo, hhi⟩ := calG_window_cone hq hramps hkA hϑlo hs0 hsπ hsinc hAlo hAhi hclo hchi hcπ
    htail
  have hsin0 : 0 < Real.sin (S.sTilt P N1 k q) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hX : 0 < S.sigma (q - 1) ^ 2 * Real.sin (S.sTilt P N1 k q) := by positivity
  constructor
  · refine lt_of_lt_of_le ?_ hlo
    have : 0 < (1 - kA * εs) * ϑlo * (1 - (ϑhi * S.sTilt P N1 k q) ^ 2 / 6) - kT * εs := by
      positivity
    calc (0 : ℝ) < ((1 - kA * εs) * ϑlo * (1 - (ϑhi * S.sTilt P N1 k q) ^ 2 / 6) - kT * εs) *
        (S.sigma (q - 1) ^ 2 * Real.sin (S.sTilt P N1 k q)) := mul_pos this hX
      _ = _ := by ring
  · refine hhi.trans ?_
    rw [hGam]
    have := mul_le_mul_of_nonneg_right hdom hX.le
    calc ((1 + kA * εs) * ϑhi * (1 + εs) + kT * εs) * S.sigma (q - 1) ^ 2 *
          Real.sin (S.sTilt P N1 k q)
        = ((1 + kA * εs) * ϑhi * (1 + εs) + kT * εs) *
          (S.sigma (q - 1) ^ 2 * Real.sin (S.sTilt P N1 k q)) := by ring
      _ ≤ (1 + K * εs) * (S.sigma (q - 1) ^ 2 * Real.sin (S.sTilt P N1 k q)) := this
      _ = (1 + K * εs) * S.sigma (q - 1) * (S.sigma (q - 1) * Real.sin (S.sTilt P N1 k q)) := by
          linarith

/-- When the polar angle `phi_m` describes the direction of `ζ_m` and `ζ_m ≠ 0`, the coefficient of
layer `m` is `calG / (N_m ‖ζ_m‖)`. -/
private theorem acoef_eq_calG_div (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} {t : ℝ} (hm : m ≠ 0)
    (hpol : Mat2.unitAt (S.phi m t) = Mat2.unitVec (S.zeta m t)) (hζ : ‖S.zeta m t‖ ≠ 0) :
    S.acoef P N1 k m t = S.calG P N1 k m t / (N P N1 m * ‖S.zeta m t‖) := by
  have hz : S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t) := by
    rw [hpol]; unfold Mat2.unitVec; rw [smul_smul]; field_simp; rw [one_smul]
  have hterm : ∀ j : ℕ, inner ℝ (Mat2.perp (S.zeta m t)) (S.ehat j t) =
      ‖S.zeta m t‖ * Real.sin (S.thetaPair j m t) := by
    intro j
    conv_lhs => rw [hz, Mat2.perp_smul, real_inner_smul_left]
    unfold SkeletonReadout.ehat SkeletonReadout.thetaPair SkeletonReadout.tilt
    rw [ite_eq_right hm]
    split_ifs
    · rw [inner_perp_unitAt_unitAt_eq_sin]
    · rw [inner_perp_unitAt_unitAt_eq_sin]
  unfold SkeletonReadout.acoef SkeletonReadout.Gbelow SkeletonReadout.calG
  rw [inner_neg_right, inner_sum, neg_neg]
  have hsum : ∑ j ∈ Finset.range m,
      inner ℝ (Mat2.perp (S.zeta m t)) ((S.ramp P N1 k j t * S.Aamp P N1 j t) • S.ehat j t) =
      ‖S.zeta m t‖ * ∑ j ∈ Finset.range m,
        S.ramp P N1 k j t * S.Aamp P N1 j t * Real.sin (S.thetaPair j m t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [real_inner_smul_right, hterm j]
    ring
  rw [hsum]
  field_simp

/-- On the stage window `[tIn, tB]` of stage `m`, every member of the landing family whose newest
covector has positive vertical component satisfies `a = calG / (N ‖ζ‖)` for the newest layer. -/
theorem familyReadout_acoef_eq_calG (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)
    (h2 : 0 < (Protocol.familyReadout W P N1 k (m + 1) l).zeta (m + 1) t 1) :
    (Protocol.familyReadout W P N1 k (m + 1) l).acoef P N1 k (m + 1) t =
      (Protocol.familyReadout W P N1 k (m + 1) l).calG P N1 k (m + 1) t /
        (N P N1 (m + 1) * ‖(Protocol.familyReadout W P N1 k (m + 1) l).zeta (m + 1) t‖) := by
  have hne : (Protocol.familyReadout W P N1 k (m + 1) l).zeta (m + 1) t ≠ 0 := fun h0 ↦ by
    rw [h0] at h2; exact absurd h2 (lt_irrefl _)
  refine acoef_eq_calG_div _ P N1 k (Nat.succ_ne_zero m) ?_ (norm_ne_zero_iff.2 hne)
  have he := familyReadout_ehat_eq W P N1 k l hw (Fin.last m) (by simpa [Fin.val_last] using h2)
  unfold SkeletonReadout.ehat at he
  rw [ite_eq_right (Nat.succ_ne_zero _)] at he
  simp only [Fin.val_last] at he
  rw [he]
  unfold Readings.ehat
  have hzq := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last m)
  simp only [Fin.val_last] at hzq
  rw [hzq]
  rfl

end SteerAcoefWindow
end StageAux
end Skeleton
end AffineCore
