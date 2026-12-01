/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

public import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerMass
import AffineCore.Skeleton.Framework.StageAux.Stage1Dip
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
import Mathlib.RingTheory.PiTensorProduct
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The steer masses of a family member

The masses of a stage are the integrals of the normalized coefficients `|ahat|` and `|bhat|` over
blend and steer, and the integral of `|Omega_{m-1}|` over the steer. Changing variables to the model
time `τ = Γ (t - tOne)` (`integral_steerTime`), the steer parts become integrals of the model
quantities `ksteer` and `W` (`ahatMass_eq_model`, `omegaMass_eq_model`), whose bounds come from the
model. The blend part is handled pointwise: `BlendBounds` asks `|ahat|` and `|bhat|` to stay within
`1 + K εs` of `Γ` on the blend of length `1/Γ`, and `blendBounds_of_letters` derives it from the
letters through `blend_ahat_gyration` and `blend_bhat_chart`.

`steerMasses_member` adds the two parts: `∫ |ahat| ≤ 2 + kSteerMass εs`,
`∫ |bhat| ≤ 2 + cLam (1 + kSteerMass εs)` from `tA` to `tB`, and
`sin s · ∫ |Omega_{m-1}| ≤ 1/2 + kDsym εs` over the steer. `MassLinks` lists the inequalities among
the letters that make the constants fit.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerMassRow

open SkeletonReadout AffineCore.StageAnalysis

/-- Change of variables to model time:
`∫_0^{Γ (t' - tOne)} f(steerTime τ) dτ = Γ ∫_{tOne}^{t'} f`. -/
private theorem integral_steerTime (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (f : ℝ → ℝ) (hΓ : S.Gam P N1 k m ≠ 0) (t' : ℝ) :
    (∫ τ in (0 : ℝ)..(S.Gam P N1 k m * (t' - S.tOne m)), f (steerTime P N1 k S m τ)) =
      S.Gam P N1 k m * ∫ t in (S.tOne m)..t', f t := by
  have h := intervalIntegral.integral_comp_add_div (a := 0) (b := S.Gam P N1 k m * (t' - S.tOne m))
    f hΓ (S.tOne m)
  unfold steerTime
  rw [h, smul_eq_mul, zero_div, add_zero, mul_div_cancel_left₀ _ hΓ, add_sub_cancel]

/-- With `Γ = σ sin s`, `sin s · ∫_{tOne}^{t'} |Omega_{m-1}|` equals the model integral of `|W|`
over the model interval. -/
private theorem omegaMass_eq_model (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (lam t' : ℝ) (hσ : 0 < S.sigma (m - 1))
    (hΓ0 : S.Gam P N1 k m ≠ 0) :
    (∫ t in (S.tOne m)..t', |S.Omega (m - 1) t|) * Real.sin (S.sTilt P N1 k m) =
      ∫ τ in (0 : ℝ)..(steerSystemOf P N1 k S m lam t').tauEnd,
        |(steerSystemOf P N1 k S m lam t').W τ| := by
  have hΓ : S.Gam P N1 k m = S.sigma (m - 1) * sinTilt P N1 k S m := by rfl
  change _ = ∫ τ in (0 : ℝ)..(S.Gam P N1 k m * (t' - S.tOne m)), |Wsh S m (steerTime P N1 k S m τ)|
  rw [integral_steerTime P N1 k S m (fun t ↦ |Wsh S m t|) hΓ0 t']
  unfold Wsh
  simp_rw [abs_div, abs_of_pos hσ]
  rw [intervalIntegral.integral_div, hΓ]
  unfold sinTilt
  field_simp

/-- If `ahat = Γ kLoop / chiOne` on the steer, then `∫_{tOne}^{t'} |ahat|` equals the model integral
of `|ksteer|` divided by `chiOne`. -/
private theorem ahatMass_eq_model (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (lam t' : ℝ) (ht : S.tOne m ≤ t') (hΓ : 0 < S.Gam P N1 k m) (hχ : 0 < chiOne S m)
    (hahat : ∀ t ∈ Icc (S.tOne m) t',
      S.ahat P N1 k m t = S.Gam P N1 k m * kLoop P N1 k S m t / chiOne S m) :
    (∫ t in (S.tOne m)..t', |S.ahat P N1 k m t|) =
      (chiOne S m)⁻¹ *
        ∫ τ in (0 : ℝ)..(steerSystemOf P N1 k S m lam t').tauEnd,
          |(steerSystemOf P N1 k S m lam t').ksteer τ| := by
  have hk : ∀ τ, (steerSystemOf P N1 k S m lam t').ksteer τ =
      kLoop P N1 k S m (steerTime P N1 k S m τ) :=
    SteerSystemBridge.ksteer_steerSystemOf P N1 k S m lam t'
  simp_rw [hk]
  change _ = (chiOne S m)⁻¹ * ∫ τ in (0 : ℝ)..(S.Gam P N1 k m * (t' - S.tOne m)),
      |kLoop P N1 k S m (steerTime P N1 k S m τ)|
  rw [integral_steerTime P N1 k S m (fun t ↦ |kLoop P N1 k S m t|) hΓ.ne' t']
  have heq : EqOn (fun t ↦ |S.ahat P N1 k m t|) (fun t ↦
      S.Gam P N1 k m / chiOne S m * |kLoop P N1 k S m t|)
      (uIcc (S.tOne m) t') := by
    intro t htI
    rw [uIcc_of_le ht] at htI
    change |S.ahat P N1 k m t| = S.Gam P N1 k m / chiOne S m * |kLoop P N1 k S m t|
    rw [hahat t htI, show S.Gam P N1 k m * kLoop P N1 k S m t / chiOne S m =
      S.Gam P N1 k m / chiOne S m * kLoop P N1 k S m t by ring, abs_mul, abs_of_pos (div_pos hΓ hχ)]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  field_simp

/-- If `a = calG / (N ‖ζ‖)`, then `ahat = Γ kLoop / chiOne`. -/
private theorem ahat_eq_of_acoef (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) {t : ℝ} (hN : N P N1 m ≠ 0) (hΓ : S.Gam P N1 k m ≠ 0) (hχ : chiOne S m ≠ 0)
    (hacoef : S.acoef P N1 k m t = S.calG P N1 k m t / (N P N1 m * ‖S.zeta m t‖)) :
    S.ahat P N1 k m t = S.Gam P N1 k m * kLoop P N1 k S m t / chiOne S m := by
  unfold kLoop SkeletonReadout.ahat
  rw [hacoef]
  by_cases hζ : ‖S.zeta m t‖ = 0
  · simp [hζ]
  by_cases hσ : S.sigma (m - 1) = 0
  · simp [hσ]
  field_simp

/-- If the model integral of `|W|` is at most `1/2 + K δ` and `K δ ≤ K' εs`, then
`sin s · ∫ |Omega_{m-1}| ≤ 1/2 + K' εs` over the steer. -/
private theorem omegaMass_le_of_model (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (lam t' : ℝ) (hσ : 0 < S.sigma (m - 1))
    (hΓ0 : S.Gam P N1 k m ≠ 0)
    {K δ K' εs : ℝ}
    (hW : (∫ τ in (0 : ℝ)..(steerSystemOf P N1 k S m lam t').tauEnd,
      |(steerSystemOf P N1 k S m lam t').W τ|) ≤
      1 / 2 + K * δ)
    (hdom : K * δ ≤ K' * εs) :
    (∫ t in (S.tOne m)..t', |S.Omega (m - 1) t|) * Real.sin (S.sTilt P N1 k m) ≤
      1 / 2 + K' * εs := by
  have hΓ : S.Gam P N1 k m = S.sigma (m - 1) * sinTilt P N1 k S m := by rfl
  rw [omegaMass_eq_model P N1 k S m lam t' hσ hΓ0]
  linarith

/-- If `chiOne ≥ 1 - δ'` with `δ' < 1` and the model integral of `|ksteer|` is at most `1 + K δ`,
then `∫ |ahat|` over the steer is at most `(1 + K δ) / (1 - δ')`. -/
private theorem ahatSteerMass_le_of_model (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) (lam t' : ℝ) (ht : S.tOne m ≤ t') (hΓ : 0 < S.Gam P N1 k m) {δ' : ℝ}
    (hχlo : 1 - δ' ≤ chiOne S m) (hδ' : δ' < 1)
    (hahat : ∀ t ∈ Icc (S.tOne m) t',
      S.ahat P N1 k m t = S.Gam P N1 k m * kLoop P N1 k S m t / chiOne S m)
    {K δ : ℝ}
    (hk : (∫ τ in (0 : ℝ)..(steerSystemOf P N1 k S m lam t').tauEnd,
        |(steerSystemOf P N1 k S m lam t').ksteer τ|) ≤ 1 + K * δ) :
    (∫ t in (S.tOne m)..t', |S.ahat P N1 k m t|) ≤ (1 + K * δ) / (1 - δ') := by
  have hχ : 0 < chiOne S m := lt_of_lt_of_le (by linarith) hχlo
  rw [ahatMass_eq_model P N1 k S m lam t' ht hΓ hχ hahat, inv_mul_eq_div]
  have h0 : 0 ≤ ∫ τ in (0 : ℝ)..(steerSystemOf P N1 k S m lam t').tauEnd,
      |(steerSystemOf P N1 k S m lam t').ksteer τ| := by
    apply intervalIntegral.integral_nonneg
    · change (0 : ℝ) ≤ S.Gam P N1 k m * (t' - S.tOne m)
      exact mul_nonneg hΓ.le (by linarith)
    · exact fun _ _ ↦ abs_nonneg _
  calc (∫ τ in (0 : ℝ)..(steerSystemOf P N1 k S m lam t').tauEnd,
        |(steerSystemOf P N1 k S m lam t').ksteer τ|) /
        chiOne S m ≤ (1 + K * δ) / chiOne S m := div_le_div_of_nonneg_right hk hχ.le
    _ ≤ (1 + K * δ) / (1 - δ') := by
        apply div_le_div_of_nonneg_left (h0.trans hk) (by linarith) hχlo

/-- On a steer that follows the prescription for `ζ_0`, the mass of `|bhat|` is at most
`(|kappa(tOne)(1 + e4)| + lam chiOne / Lam) / sin s`. -/
theorem bhatSteerMass_le (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (lam : ℝ) (hpr : Stage1SteerMass.ProfileFacts ⟨P.eta, P.eta2⟩)
    (hσ : 0 < S.sigma (m - 1)) (hsin : 0 < sinTilt P N1 k S m)
    (hΛ : 0 < SkeletonReadout.Lam P N1 k m) (hlam : 0 ≤ lam) (hχ : 0 ≤ chiOne S m)
    (hκ : kappa S m (S.tOne m) ≠ 0) {t' : ℝ} (ht' : 1 ≤ S.Gam P N1 k m * (t' - S.tOne m))
    (hsteer : ∀ t ∈ Icc (S.tOne m) t', (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t) :
    (∫ t in (S.tOne m)..t', |S.bhat m t|) ≤
      (|kappa S m (S.tOne m) * (1 + e4 S m)| + lam * chiOne S m / SkeletonReadout.Lam P N1 k m) /
        sinTilt P N1 k S m := by
  have hΓ : S.Gam P N1 k m = S.sigma (m - 1) * sinTilt P N1 k S m := by rfl
  have hΓ0 : 0 < S.Gam P N1 k m := by rw [hΓ]; exact mul_pos hσ hsin
  have hcv := integral_steerTime P N1 k S m (fun t ↦ |S.bhat m t|) hΓ0.ne' t'
  have hmem : ∀ τ ∈ Icc (0 : ℝ) (S.Gam P N1 k m * (t' - S.tOne m)), steerTime P N1 k S m τ ∈
      Icc (S.tOne m) t' := by
    intro τ hτ
    unfold steerTime
    refine ⟨le_add_of_nonneg_right (div_nonneg hτ.1 hΓ0.le), ?_⟩
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hΓ0]
    linarith [hτ.2]
  have hfirst : ∀ τ ∈ Icc (0 : ℝ) 1, |S.bhat m (steerTime P N1 k S m τ)| =
      S.sigma (m - 1) * (|kappa S m (S.tOne m) * (1 + e4 S m)| * (1 - P.eta τ)) := by
    intro τ hτ
    have hst := hsteer _ (hmem τ ⟨hτ.1, hτ.2.trans ht'⟩)
    unfold SkeletonReadout.bhat
    have hη₂0 : ∀ y ≤ (0 : ℝ), P.eta2 y = 0 := fun y hy ↦
      hpr.eta2_eq_zero (fun h ↦ absurd h.1 (not_lt.mpr hy))
    rw [hst, SteerSystemBridge.ZsteerAt_first hΓ0.ne' hΛ.le hη₂0 hκ hτ.2, abs_mul,
      abs_of_pos hσ, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤
        1 - P.eta τ by linarith [(hpr.eta_range τ).2])]
  have hdip : ∀ τ ∈ Icc (1 : ℝ) (S.Gam P N1 k m * (t' - S.tOne m)),
      |S.bhat m (steerTime P N1 k S m τ)| =
      S.sigma (m - 1) * (lam * chiOne S m *
        P.eta2 (SkeletonReadout.Lam P N1 k m * 1 * (τ - 1))) := by
    intro τ hτ
    have hst := hsteer _ (hmem τ ⟨zero_le_one.trans hτ.1, hτ.2⟩)
    unfold SkeletonReadout.bhat
    have hμ : muSteer P N1 k S m lam * SkeletonReadout.Lam P N1 k m * sinTilt P N1 k S m = lam := by
      unfold muSteer; field_simp
    rw [hst, SteerSystemBridge.ZsteerAt_dip hΓ0.ne' hΛ.ne' hpr.eta_one hτ.1, hμ, mul_one,
      show S.sigma (m - 1) * (-lam * chiOne S m * P.eta2 (SkeletonReadout.Lam P N1 k m * (τ - 1))) =
        -(S.sigma (m - 1) * (lam * chiOne S m *
          P.eta2 (SkeletonReadout.Lam P N1 k m * (τ - 1)))) by ring,
      abs_neg,
        abs_of_nonneg (mul_nonneg hσ.le (mul_nonneg (mul_nonneg hlam hχ) (hpr.eta2_nonneg _)))]
  have hA : 0 ≤ |kappa S m (S.tOne m) * (1 + e4 S m)| := abs_nonneg _
  have hG1c : Continuous fun τ : ℝ ↦
      S.sigma (m - 1) * (|kappa S m (S.tOne m) * (1 + e4 S m)| * (1 - P.eta τ)) :=
    continuous_const.mul (continuous_const.mul (continuous_const.sub hpr.eta_cont))
  have hG2c : Continuous fun τ : ℝ ↦ S.sigma (m - 1) *
      (lam * chiOne S m * P.eta2 (SkeletonReadout.Lam P N1 k m * 1 * (τ - 1))) :=
    continuous_const.mul (continuous_const.mul (hpr.eta2_cont.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))
  have hI1 : IntervalIntegrable (fun τ ↦ |S.bhat m (steerTime P N1 k S m τ)|) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hG1c.continuousOn.congr (fun τ hτ ↦ hfirst τ hτ)
  have hI2 : IntervalIntegrable (fun τ ↦ |S.bhat m (steerTime P N1 k S m τ)|) volume 1
      (S.Gam P N1 k m * (t' - S.tOne m)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht']
    exact hG2c.continuousOn.congr (fun τ hτ ↦ hdip τ hτ)
  have hB1 : (∫ τ in (0 : ℝ)..1, |S.bhat m (steerTime P N1 k S m τ)|) ≤
      S.sigma (m - 1) * |kappa S m (S.tOne m) * (1 + e4 S m)| := by
    have hle : ∀ τ ∈ Icc (0 : ℝ) 1, (fun τ ↦ |S.bhat m (steerTime P N1 k S m τ)|) τ ≤
        S.sigma (m - 1) * |kappa S m (S.tOne m) * (1 + e4 S m)| := by
      intro τ hτ
      change |S.bhat m (steerTime P N1 k S m τ)| ≤ _
      rw [hfirst τ hτ]
      have h1 : 1 - P.eta τ ≤ 1 := by linarith [(hpr.eta_range τ).1]
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hA h1) hσ.le
      simpa using this
    have hmono := intervalIntegral.integral_mono_on zero_le_one hI1 intervalIntegrable_const hle
    simpa using hmono
  have hB2 : (∫ τ in (1 : ℝ)..(S.Gam P N1 k m * (t' - S.tOne m)),
      |S.bhat m (steerTime P N1 k S m τ)|) ≤
      S.sigma (m - 1) * (lam * chiOne S m / SkeletonReadout.Lam P N1 k m) := by
    have heq : EqOn (fun τ ↦ |S.bhat m (steerTime P N1 k S m τ)|) (fun τ ↦
        S.sigma (m - 1) * (lam * chiOne S m) *
        P.eta2 (SkeletonReadout.Lam P N1 k m * 1 * (τ - 1))) (uIcc 1
          (S.Gam P N1 k m * (t' - S.tOne m))) := by
      intro τ hτ
      rw [uIcc_of_le ht'] at hτ
      change |S.bhat m (steerTime P N1 k S m τ)| = S.sigma (m - 1) * (lam * chiOne S m) *
        P.eta2 (SkeletonReadout.Lam P N1 k m * 1 * (τ - 1))
      rw [hdip τ hτ]; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
    have hη := Stage1Dip.integral_eta2_rescaled_le P.eta2 (SkeletonReadout.Lam P N1 k m) 1 1
      (S.Gam P N1 k m * (t' - S.tOne m)) hΛ one_pos hpr.eta2_cont hpr.eta2_nonneg hpr.eta2_support
      hpr.eta2_integral
    have := mul_le_mul_of_nonneg_left hη (mul_nonneg hσ.le (mul_nonneg hlam hχ))
    calc S.sigma (m - 1) * (lam * chiOne S m) *
          ∫ τ in (1 : ℝ)..(S.Gam P N1 k m * (t' - S.tOne m)),
            P.eta2 (SkeletonReadout.Lam P N1 k m * 1 * (τ - 1))
        ≤ S.sigma (m - 1) * (lam * chiOne S m) * (1 / (SkeletonReadout.Lam P N1 k m * 1)) := this
      _ = S.sigma (m - 1) * (lam * chiOne S m / SkeletonReadout.Lam P N1 k m) := by ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have htot : S.Gam P N1 k m * ∫ t in (S.tOne m)..t', |S.bhat m t| ≤
      S.sigma (m - 1) * (|kappa S m (S.tOne m) * (1 + e4 S m)| +
        lam * chiOne S m / SkeletonReadout.Lam P N1 k m) := by
    linarith
  rw [le_div_iff₀ hsin]
  have := htot
  rw [hΓ] at this
  nlinarith [this, hσ]

/-- Pointwise bounds on the blend `[tA, tOne]` of length `1/Γ`: `|ahat|` and `|bhat|` are integrable
and at most `(1 + Ka εs) Γ` and `(1 + Kb εs) Γ`. -/
structure BlendBounds (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Ka Kb εs : ℝ) : Prop where
  /-- The blend starts before it ends. -/
  tA_le : S.tA m ≤ S.tOne m
  /-- The blend lasts `1/Γ`. -/
  len : S.tOne m - S.tA m = 1 / S.Gam P N1 k m
  /-- The growth rate is positive. -/
  Gam_pos : 0 < S.Gam P N1 k m
  /-- `|ahat|` is integrable on the blend. -/
  ahat_int : IntervalIntegrable (fun t ↦ |S.ahat P N1 k m t|) volume (S.tA m) (S.tOne m)
  /-- `|bhat|` is integrable on the blend. -/
  bhat_int : IntervalIntegrable (fun t ↦ |S.bhat m t|) volume (S.tA m) (S.tOne m)
  /-- `|ahat| ≤ (1 + Ka εs) Γ` on the blend. -/
  ahat_le : ∀ t ∈ Icc (S.tA m) (S.tOne m), |S.ahat P N1 k m t| ≤ (1 + Ka * εs) * S.Gam P N1 k m
  /-- `|bhat| ≤ (1 + Kb εs) Γ` on the blend. -/
  bhat_le : ∀ t ∈ Icc (S.tA m) (S.tOne m), |S.bhat m t| ≤ (1 + Kb * εs) * S.Gam P N1 k m

/-- The blend mass of `|ahat|` is at most `1 + Ka εs`. -/
private theorem BlendBounds.ahat_mass_le {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ}
    {Ka Kb εs : ℝ} (B : BlendBounds P N1 k S m Ka Kb εs) :
    (∫ t in (S.tA m)..(S.tOne m), |S.ahat P N1 k m t|) ≤ 1 + Ka * εs := by
  have h := intervalIntegral.integral_mono_on B.tA_le B.ahat_int intervalIntegrable_const B.ahat_le
  rw [intervalIntegral.integral_const, smul_eq_mul, B.len] at h
  have hΓ := B.Gam_pos.ne'
  calc (∫ t in (S.tA m)..(S.tOne m), |S.ahat P N1 k m t|) ≤
        1 / S.Gam P N1 k m * ((1 + Ka * εs) * S.Gam P N1 k m) := h
    _ = 1 + Ka * εs := by field_simp

/-- The blend mass of `|bhat|` is at most `1 + Kb εs`. -/
private theorem BlendBounds.bhat_mass_le {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ}
    {Ka Kb εs : ℝ} (B : BlendBounds P N1 k S m Ka Kb εs) :
    (∫ t in (S.tA m)..(S.tOne m), |S.bhat m t|) ≤ 1 + Kb * εs := by
  have h := intervalIntegral.integral_mono_on B.tA_le B.bhat_int intervalIntegrable_const B.bhat_le
  rw [intervalIntegral.integral_const, smul_eq_mul, B.len] at h
  have hΓ := B.Gam_pos.ne'
  calc (∫ t in (S.tA m)..(S.tOne m), |S.bhat m t|) ≤
        1 / S.Gam P N1 k m * ((1 + Kb * εs) * S.Gam P N1 k m) := h
    _ = 1 + Kb * εs := by field_simp

/-- The masses of one family member `R` with the times of `S`. With the blend bounds, the steer
following its prescription, the model bounds on `∫ |ksteer|` and `∫ |W|` and the mass links among
the letters, `∫ |ahat| ≤ 2 + kSteerMass εs` and `∫ |bhat| ≤ 2 + cLam (1 + kSteerMass εs)` over
`[tA, tB]`, and `sin s · ∫ |Omega_{m-1}| ≤ 1/2 + kDsym εs` over the steer. -/
theorem steerMasses_member (L : StageLetters) (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S R : SkeletonReadout) (m : ℕ) (lam : ℝ)
    (htA : R.tA m = S.tA m) (htOne : R.tOne m = S.tOne m) (htB : R.tB m = S.tB m)
    (hsTilt : R.sTilt P N1 k m = S.sTilt P N1 k m)
    {Ka Kb : ℝ} (B : BlendBounds P N1 k R m Ka Kb εs)
    (hpr : Stage1SteerMass.ProfileFacts ⟨P.eta, P.eta2⟩)
    (hσ : 0 < R.sigma (m - 1)) (hsin : 0 < sinTilt P N1 k R m)
    (hΛ : 0 < SkeletonReadout.Lam P N1 k m) (hlam : 0 ≤ lam) (hN : N P N1 m ≠ 0)
    {δ' : ℝ} (hχlo : 1 - δ' ≤ chiOne R m) (hδ' : δ' < 1)
    (hκ : kappa R m (R.tOne m) ≠ 0) (htb : 1 ≤ R.Gam P N1 k m * (R.tB m - R.tOne m))
    (hsteer : ∀ t ∈ Icc (R.tOne m) (R.tB m), (R.zeta m t) 0 = R.ZsteerAt P N1 k m lam t)
    (hacoef : ∀ t ∈ Icc (R.tOne m) (R.tB m),
      R.acoef P N1 k m t = R.calG P N1 k m t / (N P N1 m * ‖R.zeta m t‖))
    (hintA : IntervalIntegrable (fun t ↦ |R.ahat P N1 k m t|) volume (R.tOne m) (R.tB m))
    (hintB : IntervalIntegrable (fun t ↦ |R.bhat m t|) volume (R.tOne m) (R.tB m))
    (hintW : IntervalIntegrable (fun t ↦ |R.Omega (m - 1) t|) volume (R.tOne m) (R.tB m))
    {Km δ : ℝ}
    (hk : (∫ τ in (0 : ℝ)..(steerSystemOf P N1 k R m lam (R.tB m)).tauEnd,
        |(steerSystemOf P N1 k R m lam (R.tB m)).ksteer τ|) ≤ 1 + Km * δ)
    (hW : (∫ τ in (0 : ℝ)..(steerSystemOf P N1 k R m lam (R.tB m)).tauEnd,
        |(steerSystemOf P N1 k R m lam (R.tB m)).W τ|) ≤ 1 / 2 + Km * δ)
    (hdomA : (1 + Ka * εs) + (1 + Km * δ) / (1 - δ') ≤ 2 + L.kSteerMass * εs)
    (hdomB : (1 + Kb * εs) + (|kappa R m (R.tOne m) * (1 + e4 R m)| +
            lam * chiOne R m / SkeletonReadout.Lam P N1 k m) /
        sinTilt P N1 k R m ≤ 2 + P.cLam * (1 + L.kSteerMass * εs))
    (hdomW : Km * δ ≤ L.kDsym * εs) :
    IntervalIntegrable (fun t ↦ |R.ahat P N1 k m t|) volume (S.tA m) (S.tB m) ∧
      IntervalIntegrable (fun t ↦ |R.bhat m t|) volume (S.tA m) (S.tB m) ∧
      IntervalIntegrable (fun t ↦ |R.Omega (m - 1) t|) volume (S.tOne m) (S.tB m) ∧
      (∫ t in (S.tA m)..(S.tB m), |R.ahat P N1 k m t|) ≤ 2 + L.kSteerMass * εs ∧
      (∫ t in (S.tA m)..(S.tB m), |R.bhat m t|) ≤ 2 + P.cLam * (1 + L.kSteerMass * εs) ∧
      (∫ t in (S.tOne m)..(S.tB m), |R.Omega (m - 1) t|) * Real.sin (S.sTilt P N1 k m) ≤
        1 / 2 + L.kDsym * εs := by
  have hΓ : R.Gam P N1 k m = R.sigma (m - 1) * sinTilt P N1 k R m := by rfl
  rw [← htA, ← htOne, ← htB, ← hsTilt]
  have hΓ0 : 0 < R.Gam P N1 k m := by rw [hΓ]; exact mul_pos hσ hsin
  have hχ : 0 < chiOne R m := lt_of_lt_of_le (by linarith) hχlo
  have ht1b : R.tOne m ≤ R.tB m := by
    by_contra h
    have : R.Gam P N1 k m * (R.tB m - R.tOne m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hΓ0.le (by linarith)
    linarith
  have hahat : ∀ t ∈ Icc (R.tOne m) (R.tB m),
      R.ahat P N1 k m t = R.Gam P N1 k m * kLoop P N1 k R m t / chiOne R m :=
    fun t ht ↦ ahat_eq_of_acoef P N1 k R m hN hΓ0.ne' hχ.ne' (hacoef t ht)
  refine ⟨B.ahat_int.trans hintA, B.bhat_int.trans hintB, hintW, ?_, ?_, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals B.ahat_int hintA]
    have h1 := B.ahat_mass_le
    have h2 := ahatSteerMass_le_of_model P N1 k R m lam (R.tB m) ht1b hΓ0 hχlo hδ' hahat hk
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals B.bhat_int hintB]
    have h1 := B.bhat_mass_le
    have h2 := bhatSteerMass_le P N1 k R m lam hpr hσ hsin hΛ hlam hχ.le hκ htb hsteer
    linarith
  · exact omegaMass_le_of_model P N1 k R m lam (R.tB m) hσ hΓ0.ne' hW hdomW

/-- From the steer facts, `|Omega_{m-1}|` and `|bhat|` of the family readout are integrable on
`[tOne, t']`. -/
theorem integrable_Omega_bhat {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    {lam t' : ℝ} (hF : SteerClosedFacts.SteerFacts W P εs N1 k n lam t') (hn : 1 ≤ n) :
    IntervalIntegrable (fun t ↦
      |(Protocol.familyReadout W P N1 k (n + 1) lam).Omega (n + 1 - 1) t|) volume
        (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t' ∧
      IntervalIntegrable (fun t ↦
        |(Protocol.familyReadout W P N1 k (n + 1) lam).bhat (n + 1) t|) volume
        (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t' := by
  have hsub : Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t' ⊆
      Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) :=
    Icc_subset_Icc hF.tIn_le_tOne hF.le_tB
  have hI : uIcc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t' =
      Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t' := uIcc_of_le hF.tOne_le
  constructor
  · have h := (ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k lam
        hF.sol ⟨n - 1, by omega⟩).1
    have hidx : (⟨n - 1, by omega⟩ : Fin (n + 1)).val + 1 = n + 1 - 1 := by simp; omega
    rw [hidx] at h
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    exact (h.mono hsub).abs
  · have h := (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k lam hF.sol (Fin.last n)).1
    simp only [Fin.val_last] at h
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    unfold SkeletonReadout.bhat
    refine (continuousOn_const.mul ?_).abs
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp_continuousOn h).mono hsub

/-- `x ≤ (24/23) sin x` for `0 < x ≤ 1/2`. -/
private theorem le_sin_mul {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) : x ≤ 24 / 23 * Real.sin x := by
  have h := Real.sin_gt_sub_cube hx0
  have h2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [mul_nonneg hx0.le (sub_nonneg.2 h2)]

/-- For `y, z ∈ [0, 1/2]`, `1 + y ≤ (1 + 2y + 9z)(1 - z)^2`. -/
private theorem absorb_blend {y z : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / 2) :
    (1 + y) ≤ (1 + 2 * y + 9 * z) * (1 - z) ^ 2 := by
  nlinarith [mul_nonneg hz (sub_nonneg.2 hz'), mul_nonneg hy (sub_nonneg.2 hz'), mul_nonneg hy hz,
    mul_nonneg (mul_nonneg hz hz) (sub_nonneg.2 hz'),
      mul_nonneg (mul_nonneg hy hz) (sub_nonneg.2 hz'),
    mul_nonneg (sub_nonneg.2 hy') hz, sq_nonneg z, mul_nonneg (sq_nonneg z) hz]

/-- Arithmetic for `ahat` on the blend: if `ahat = G / (χ σ)` with `G = A κ/χ + Gold`, the amplitude
`A` within `kA ε` of `σ^2`, `κ ≤ sin s`, `χ ≥ 1 - kρ ε` and `|Gold| ≤ kO ε σ^2 s`, then
`|ahat| ≤ (1 + (2 kA + 9 kρ + 3 kO) ε) σ sin s`. -/
private theorem blend_ahat_gyration {ah G Gold A κ χ σ s ε kA kρ kO : ℝ} (hσ : 0 < σ) (hs0 : 0 < s)
    (hs : s ≤ 1 / 2) (hah : ah = G / (χ * σ)) (hG : G = A * (κ / χ) + Gold)
    (hA0 : 0 ≤ A) (hA : A ≤ (1 + kA * ε) * σ ^ 2) (hκ0 : 0 ≤ κ) (hκ : κ ≤ Real.sin s)
    (hχ : 1 - kρ * ε ≤ χ) (hold : |Gold| ≤ kO * ε * σ ^ 2 * s)
    (hkA : 0 ≤ kA * ε) (hkA' : kA * ε ≤ 1 / 2) (hkρ : 0 ≤ kρ * ε) (hkρ' : kρ * ε ≤ 1 / 2)
    (hkO : 0 ≤ kO * ε) :
    |ah| ≤ (1 + (2 * kA + 9 * kρ + 3 * kO) * ε) * (σ * Real.sin s) := by
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hχ0 : 0 < χ := by linarith
  have hss := le_sin_mul hs0 hs
  rw [hah, hG, abs_div, abs_of_pos (mul_pos hχ0 hσ)]
  have h1 : |A * (κ / χ) + Gold| ≤ A * (κ / χ) + kO * ε * σ ^ 2 * s := by
    have := abs_add_le (A * (κ / χ)) Gold
    rw [abs_of_nonneg (mul_nonneg hA0 (div_nonneg hκ0 hχ0.le))] at this
    linarith
  rw [div_le_iff₀ (mul_pos hχ0 hσ)]
  have hmain : A * (κ / χ) ≤ (1 + kA * ε) * σ ^ 2 * Real.sin s / χ := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul hA hκ hκ0 (by positivity)) hχ0.le
  have hz : 0 < 1 - kρ * ε := by linarith
  have hab := absorb_blend hkA hkA' hkρ hkρ'
  have hsq : (1 - kρ * ε) ^ 2 ≤ χ ^ 2 := pow_le_pow_left₀ hz.le hχ 2
  have hkey : (1 + kA * ε) ≤ (1 + 2 * (kA * ε) + 9 * (kρ * ε)) * χ ^ 2 :=
    hab.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hkey' : (1 + kA * ε) / χ ≤ (1 + 2 * (kA * ε) + 9 * (kρ * ε)) * χ := by
    rw [div_le_iff₀ hχ0]; nlinarith
  have hold' : 24 / 23 * (kO * ε) ≤ 3 * (kO * ε) * χ := by nlinarith
  have hQ : 0 < σ ^ 2 * Real.sin s := by positivity
  calc |A * (κ / χ) + Gold| ≤ A * (κ / χ) + kO * ε * σ ^ 2 * s := h1
    _ ≤ (1 + kA * ε) * σ ^ 2 * Real.sin s / χ + kO * ε * σ ^ 2 * (24 / 23 * Real.sin s) := by
        have := mul_le_mul_of_nonneg_left hss (show 0 ≤ kO * ε * σ ^ 2 by positivity)
        linarith
    _ = (σ ^ 2 * Real.sin s) * ((1 + kA * ε) / χ + 24 / 23 * (kO * ε)) := by ring
    _ ≤ (σ ^ 2 * Real.sin s) * ((1 + 2 * (kA * ε) + 9 * (kρ * ε)) * χ + 3 * (kO * ε) * χ) :=
        mul_le_mul_of_nonneg_left (by linarith) hQ.le
    _ = (1 + (2 * kA + 9 * kρ + 3 * kO) * ε) * (σ * Real.sin s) * (χ * σ) := by ring

/-- Arithmetic for `bhat` on the blend: if `bhat = σ ζ_1` with `ζ_1 = χ sin φ`, `φ = ϑ + φ'`,
`sin ϑ = κ / χ`, `χ ≤ 23/12`, `0 ≤ κ ≤ sin s` and `|φ'| ≤ kB ε s`, then
`|bhat| ≤ (1 + 2 kB ε) σ sin s`. -/
private theorem blend_bhat_chart {bh ζ1 χ φ ϑ φ' κ σ s ε kB : ℝ} (hσ : 0 < σ) (hs0 : 0 < s)
    (hs : s ≤ 1 / 2) (hbh : bh = σ * ζ1) (hchart : ζ1 = χ * Real.sin φ) (hφ : φ = ϑ + φ')
    (hsinϑ : Real.sin ϑ = κ / χ)
    (hχ0 : 0 < χ) (hχ : χ ≤ 23 / 12) (hκ0 : 0 ≤ κ) (hκ : κ ≤ Real.sin s) (hφ' : |φ'| ≤ kB * ε * s)
    (hkB : 0 ≤ kB * ε) :
    |bh| ≤ (1 + 2 * kB * ε) * (σ * Real.sin s) := by
  have hss := le_sin_mul hs0 hs
  have hζ : ζ1 = κ * Real.cos φ' + χ * Real.cos ϑ * Real.sin φ' := by
    rw [hchart, hφ, Real.sin_add, mul_add, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [hsinϑ]; field_simp
  have h1 : |ζ1| ≤ κ + χ * |φ'| := by
    rw [hζ]
    calc |κ * Real.cos φ' + χ * Real.cos ϑ * Real.sin φ'|
        ≤ |κ * Real.cos φ'| + |χ * Real.cos ϑ * Real.sin φ'| := abs_add_le _ _
      _ ≤ κ + χ * |φ'| := by
          have a1 : |κ * Real.cos φ'| ≤ κ := by
            rw [abs_mul, abs_of_nonneg hκ0]
            exact mul_le_of_le_one_right hκ0 (Real.abs_cos_le_one _)
          have a2 : |χ * Real.cos ϑ * Real.sin φ'| ≤ χ * |φ'| := by
            rw [abs_mul, abs_mul, abs_of_pos hχ0]
            calc χ * |Real.cos ϑ| * |Real.sin φ'| ≤ χ * 1 * |φ'| :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hχ0.le)
                    (Real.abs_sin_le_abs)
                    (abs_nonneg _) (by positivity)
              _ = χ * |φ'| := by ring
          linarith
  rw [hbh, abs_mul, abs_of_pos hσ]
  have h2 : χ * |φ'| ≤ 23 / 12 * (kB * ε * s) := mul_le_mul hχ hφ' (abs_nonneg _) (by norm_num)
  have h3 : 23 / 12 * (kB * ε * s) ≤ 2 * kB * ε * Real.sin s := by nlinarith
  nlinarith [h1, h2, h3, hκ]

/-- If `e^{x₀}` lies in `[1 - g, 1 + 2g]`, `|x - x₀| ≤ b` and `2g + b ≤ 1/2`, then `e^x` lies in
`[1 - (2g + b), 23/12]`. -/
theorem exp_window_of_boxes {x x₀ g b : ℝ} (hlo : 1 - g ≤ Real.exp x₀)
    (hhi : Real.exp x₀ ≤ 1 + 2 * g)
    (hd : |x - x₀| ≤ b) (hb : 0 ≤ b) (hsm : 2 * g + b ≤ 1 / 2) :
    1 - (2 * g + b) ≤ Real.exp x ∧ Real.exp x ≤ 23 / 12 := by
  have hg : 0 ≤ g := by linarith
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  have hx : Real.exp x = Real.exp x₀ * Real.exp (x - x₀) := by cas
  have hE0 : 0 ≤ Real.exp x₀ := (Real.exp_pos _).le
  constructor
  · have hlow2 : 1 - b ≤ Real.exp (x - x₀) := by
      have := Real.add_one_le_exp (x - x₀); linarith
    have hb1 : 0 ≤ 1 - b := by linarith
    calc 1 - (2 * g + b) ≤ (1 - g) * (1 - b) := by nlinarith [mul_nonneg hg hb]
      _ ≤ Real.exp x₀ * Real.exp (x - x₀) := mul_le_mul hlo hlow2 hb1 hE0
      _ = Real.exp x := hx.symm
  · have hup1 : Real.exp x₀ ≤ Real.exp (2 * g) := by
      have := Real.add_one_le_exp (2 * g); linarith
    have hup2 : Real.exp (x - x₀) ≤ Real.exp b := Real.exp_le_exp.2 h2
    have hprod : Real.exp x ≤ Real.exp (2 * g + b) := by
      rw [hx, Real.exp_add]
      exact mul_le_mul hup1 hup2 (Real.exp_pos _).le (Real.exp_pos _).le
    have hhalf : Real.exp (2 * g + b) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hsm
    have hsq : Real.exp (1 / 2) ^ 2 < (23 / 12) ^ 2 := by cega
    have := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    linarith

/-- The blend bounds with `Ka = 2 kA + 9 kρ + 3 kO` and `Kb = 2 kB`, from windows on the blend for
the previous amplitude, `kappa`, the top length, the old part `Gold` of `calG` and the previous
tilt, and continuity of `ahat` and `ζ_0` on the blend. -/
theorem blendBounds_of_letters (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    {εs kA kρ kO kB : ℝ} (Gold : ℝ → ℝ) (htA : S.tA m ≤ S.tOne m)
    (hlen : S.tOne m - S.tA m = 1 / S.Gam P N1 k m)
    (hσ : 0 < S.sigma (m - 1)) (hs0 : 0 < S.sTilt P N1 k m) (hs : S.sTilt P N1 k m ≤ 1 / 2)
    (hkA : 0 ≤ kA * εs) (hkA' : kA * εs ≤ 1 / 2) (hkρ : 0 ≤ kρ * εs) (hkρ' : kρ * εs ≤ 1 / 2)
    (hkO : 0 ≤ kO * εs) (hkB : 0 ≤ kB * εs)
    (hwin : ∀ t ∈ Icc (S.tA m) (S.tOne m),
      S.calG P N1 k m t = S.Aamp P N1 (m - 1) t * Real.sin (S.vartheta m t) + Gold t ∧
      |Gold t| ≤ kO * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m ∧
      Real.sin (S.vartheta m t) = kappa S m t / ‖S.zeta m t‖ ∧
      0 ≤ S.Aamp P N1 (m - 1) t ∧ S.Aamp P N1 (m - 1) t ≤ (1 + kA * εs) * S.sigma (m - 1) ^ 2 ∧
      0 ≤ kappa S m t ∧ kappa S m t ≤ sinTilt P N1 k S m ∧
      1 - kρ * εs ≤ ‖S.zeta m t‖ ∧ ‖S.zeta m t‖ ≤ 23 / 12 ∧
      (S.zeta m t) 0 = ‖S.zeta m t‖ * Real.sin (S.phi m t) ∧
      S.phi m t = S.vartheta m t + S.phi (m - 1) t ∧
      |S.phi (m - 1) t| ≤ kB * εs * S.sTilt P N1 k m)
    (hacont : ContinuousOn (S.ahat P N1 k m) (Icc (S.tA m) (S.tOne m)))
    (hζcont : ContinuousOn (fun t ↦ (S.zeta m t) 0) (Icc (S.tA m) (S.tOne m))) :
    BlendBounds P N1 k S m (2 * kA + 9 * kρ + 3 * kO) (2 * kB) εs := by
  have hΓ : S.Gam P N1 k m = S.sigma (m - 1) * sinTilt P N1 k S m := by rfl
  have hsin : 0 < sinTilt P N1 k S m := by
    unfold sinTilt; exact Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hΓ0 : 0 < S.Gam P N1 k m := by rw [hΓ]; exact mul_pos hσ hsin
  have hI : uIcc (S.tA m) (S.tOne m) = Icc (S.tA m) (S.tOne m) := uIcc_of_le htA
  exact
    { tA_le := htA
      len := hlen
      Gam_pos := hΓ0
      ahat_int := by
        apply ContinuousOn.intervalIntegrable; rw [hI]; exact hacont.abs
      bhat_int := by
        apply ContinuousOn.intervalIntegrable; rw [hI]
        unfold SkeletonReadout.bhat
        exact (continuousOn_const.mul hζcont).abs
      ahat_le := by
        intro t ht
        obtain ⟨hG, hold, hsinϑ, hA0, hA, hκ0, hκ, hχlo, _, _, _, _⟩ := hwin t ht
        rw [hΓ, show (1 + (2 * kA + 9 * kρ + 3 * kO) * εs) *
            (S.sigma (m - 1) * sinTilt P N1 k S m) =
          (1 + (2 * kA + 9 * kρ + 3 * kO) * εs) *
            (S.sigma (m - 1) * Real.sin (S.sTilt P N1 k m)) from rfl]
        refine blend_ahat_gyration (Gold := Gold t) (A := S.Aamp P N1 (m - 1) t) (κ := kappa S m t)
          (χ := ‖S.zeta m t‖) hσ hs0 hs rfl ?_ hA0 hA hκ0 hκ hχlo hold hkA hkA' hkρ hkρ' hkO
        rw [hG, hsinϑ]
      bhat_le := by
        intro t ht
        obtain ⟨_, _, hsinϑ, _, _, hκ0, hκ, hχlo, hχhi, hchart, hφ, hφ'⟩ := hwin t ht
        have hχ0 : 0 < ‖S.zeta m t‖ := by linarith
        rw [hΓ, show (1 + 2 * kB * εs) * (S.sigma (m - 1) * sinTilt P N1 k S m) =
          (1 + 2 * kB * εs) * (S.sigma (m - 1) * Real.sin (S.sTilt P N1 k m)) from rfl]
        exact blend_bhat_chart (ζ1 := (S.zeta m t) 0) hσ hs0 hs rfl hchart hφ hsinϑ hχ0 hχhi
            hκ0 hκ hφ' hkB }

/-- For `d ≤ 1` and `e ∈ [0, 1/2]`, `1 + d ≤ (1 + d + 4e)(1 - e)`. -/
private theorem absorb_steer {d e : ℝ} (hd' : d ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    1 + d ≤ (1 + d + 4 * e) * (1 - e) := by nlinarith

/-- The inequalities among the letters behind the steer masses: the sum of the blend and steer
constants is at most `kSteerMass`, the model constant `K` times the model size is at most `kDsym`,
the sizes are small (`≤ 1`, `≤ 1/2`), and the letters involved are nonnegative. -/
structure MassLinks (L : StageLetters) (εs K : ℝ) : Prop where
  /-- The common steering-model mass constant is nonnegative. -/
  K_nonneg : 0 ≤ K
  /-- The constants of the `ahat` and `bhat` masses add up to at most `kSteerMass`. -/
  linkA : K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + 2 * L.kEpsA +
    9 * (2 * L.kGrowthDrift + L.kBlendDrift) +
      3 * L.kOldGrad + 2 * L.kBlendPrev + L.kE4 + 4 * L.kChi1 ≤ L.kSteerMass
  /-- The constant of the vorticity mass is at most `kDsym`. -/
  linkW : K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kDsym
  /-- The model size `K (1 + kRed + kChi1 + kW0 + kV0) εs` is at most `1`. -/
  small_box : K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ 1
  /-- `(kEpsA + 2 kGrowthDrift + kBlendDrift) εs ≤ 1/2`. -/
  small_joint : (L.kEpsA + 2 * L.kGrowthDrift + L.kBlendDrift) * εs ≤ 1 / 2
  /-- `kChi1 εs ≤ 1/2`. -/
  small_chi1 : L.kChi1 * εs ≤ 1 / 2
  /-- The stage error size is nonnegative. -/
  εs_nonneg : 0 ≤ εs
  /-- The older-gradient contribution to the mass bound has a nonnegative coefficient. -/
  kOldGrad_nonneg : 0 ≤ L.kOldGrad
  /-- The amplitude-error contribution to the mass bound has a nonnegative coefficient. -/
  kEpsA_nonneg : 0 ≤ L.kEpsA
  /-- The combined growth and blend drift coefficient `2*kGrowthDrift+kBlendDrift` is
  nonnegative. -/
  kDrift_nonneg : 0 ≤ 2 * L.kGrowthDrift + L.kBlendDrift
  /-- The previous-layer blend contribution has a nonnegative coefficient. -/
  kBlendPrev_nonneg : 0 ≤ L.kBlendPrev
  /-- The `E4` error coefficient in the mass estimate is nonnegative. -/
  kE4_nonneg : 0 ≤ L.kE4
  /-- The initial covector-length error coefficient is nonnegative. -/
  kChi1_nonneg : 0 ≤ L.kChi1
  /-- The combined model coefficient `1+kRed+kChi1+kW0+kV0` is nonnegative. -/
  kBox_nonneg : 0 ≤ 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0

/-- `kEpsA εs ≤ 1/2`. -/
theorem MassLinks.small_epsA {L : StageLetters} {εs K : ℝ} (ml : MassLinks L εs K) :
    L.kEpsA * εs ≤ 1 / 2 := by
  nlinarith [ml.small_joint, mul_nonneg ml.kDrift_nonneg ml.εs_nonneg]

/-- `(2 kGrowthDrift + kBlendDrift) εs ≤ 1/2`. -/
theorem MassLinks.small_drift {L : StageLetters} {εs K : ℝ} (ml : MassLinks L εs K) :
    (2 * L.kGrowthDrift + L.kBlendDrift) * εs ≤ 1 / 2 := by
  nlinarith [ml.small_joint, mul_nonneg ml.kEpsA_nonneg ml.εs_nonneg]

/-- The blend mass bound of `ahat` plus the steer mass bound is at most `2 + kSteerMass εs`. -/
theorem MassLinks.domA {L : StageLetters} {εs K : ℝ} (ml : MassLinks L εs K) :
    (1 + (2 * L.kEpsA + 9 * (2 * L.kGrowthDrift + L.kBlendDrift) + 3 * L.kOldGrad) * εs) +
        (1 + K * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs)) / (1 - L.kChi1 * εs) ≤
      2 + L.kSteerMass * εs := by
  have he' := ml.small_chi1
  have he : 0 ≤ L.kChi1 * εs := mul_nonneg ml.kChi1_nonneg ml.εs_nonneg
  have hd' : K * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) ≤ 1 := by
    rw [← mul_assoc]; exact ml.small_box
  have hpos : 0 < 1 - L.kChi1 * εs := by linarith
  have hsteer : (1 + K * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs)) / (1 - L.kChi1 * εs) ≤
      1 + K * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) + 4 * (L.kChi1 * εs) := by
    rw [div_le_iff₀ hpos]; exact absorb_steer hd' he he'
  have hrest : 0 ≤ (2 * L.kBlendPrev + L.kE4) * εs :=
    mul_nonneg (by linarith [ml.kBlendPrev_nonneg, ml.kE4_nonneg]) ml.εs_nonneg
  have hA := mul_le_mul_of_nonneg_right ml.linkA ml.εs_nonneg
  nlinarith [hsteer, hrest, hA]

/-- For `cLam ≥ 1`, `A ≤ sin s (1 + kE4 εs)` and `B ≤ cLam sin s (1 + kChi1 εs)`, the blend bound
`1 + 2 kBlendPrev εs` plus `(A + B) / sin s` is at most `2 + cLam (1 + kSteerMass εs)`. -/
theorem MassLinks.domB {L : StageLetters} {εs K : ℝ} (ml : MassLinks L εs K) {cLam A B sins : ℝ}
    (hc : 1 ≤ cLam) (hsin : 0 < sins) (hA : A ≤ sins * (1 + L.kE4 * εs))
    (hB : B ≤ cLam * sins * (1 + L.kChi1 * εs)) :
    (1 + 2 * L.kBlendPrev * εs) + (A + B) / sins ≤ 2 + cLam * (1 + L.kSteerMass * εs) := by
  have h1 : (A + B) / sins ≤ (1 + L.kE4 * εs) + cLam * (1 + L.kChi1 * εs) := by
    rw [div_le_iff₀ hsin]; nlinarith
  have hLA := ml.linkA
  have hε := ml.εs_nonneg
  have hsh : 2 * L.kBlendPrev + L.kE4 + cLam * L.kChi1 ≤ cLam * L.kSteerMass := by
    have hK : 0 ≤ K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) :=
      mul_nonneg ml.K_nonneg ml.kBox_nonneg
    have h4 : 4 * L.kChi1 + 2 * L.kBlendPrev + L.kE4 ≤ L.kSteerMass := by
      nlinarith [ml.kOldGrad_nonneg, ml.kEpsA_nonneg, ml.kDrift_nonneg]
    nlinarith [ml.kChi1_nonneg, ml.kBlendPrev_nonneg, ml.kE4_nonneg, h4]
  have := mul_le_mul_of_nonneg_right hsh hε
  nlinarith [h1, this]

/-- The model error of the vorticity mass is at most `kDsym εs`. -/
theorem MassLinks.domW {L : StageLetters} {εs K : ℝ} (ml : MassLinks L εs K) :
    K * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) ≤ L.kDsym * εs := by
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ml.linkW ml.εs_nonneg

/-- The mass links from the row of inequalities on the letters, for valid letters, `εs ≥ 0` and
`K ≥ 0`. -/
theorem massLinks_of_row {L : StageLetters} {εs K : ℝ} (hL : L.Valid) (hε : 0 ≤ εs) (hK : 0 ≤ K)
    (hA : K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + 2 * L.kEpsA +
        9 * (2 * L.kGrowthDrift + L.kBlendDrift) + 3 * L.kOldGrad + 2 * L.kBlendPrev + L.kE4 +
        4 * L.kChi1 + L.kGamma + 2 ≤ L.kSteerMass)
    (hW : K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kDsym)
    (hs1 : K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ 1)
    (hs2 : (L.kEpsA + 2 * L.kGrowthDrift + L.kBlendDrift) * εs ≤ 1 / 2)
    (hs3 : L.kChi1 * εs ≤ 1 / 2) :
    MassLinks L εs K :=
  { K_nonneg := hK
    linkA := by linarith [hL.kGamma_pos]
    linkW := hW
    small_box := hs1
    small_joint := hs2
    small_chi1 := hs3
    εs_nonneg := hε
    kOldGrad_nonneg := hL.kOldGrad_pos.le
    kEpsA_nonneg := hL.kEpsA_pos.le
    kDrift_nonneg := by linarith [hL.kGrowthDrift_pos, hL.kBlendDrift_pos]
    kBlendPrev_nonneg := hL.kBlendPrev_pos.le
    kE4_nonneg := hL.kE4_pos.le
    kChi1_nonneg := hL.kChi1_pos.le
    kBox_nonneg := by linarith [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos] }

end SteerMassRow
end StageAux
end Skeleton
end AffineCore
