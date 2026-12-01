/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.StageField
public import AffineCore.Design.Statement.Schedule
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.Order.CompletePartialOrder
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

/-!
# The steer profiles and the mass of the steer term

`ProfileFacts` lists what the first-stage steer uses about the profiles: `eta` continuous, monotone,
`0` on `(-∞, 0]` and `1` on `[1, ∞)`, and `eta2` continuous, nonnegative, supported in `(0, 1)` with
mass `1`. Under it `Zsteer` is `z1 (1 - eta)` during the first clock unit and `-lam chi1 eta2`
during the kick, and the integral of `|Zsteer|` over the steer is at most
`|z1| / Gam + |lam| |chi1| / (Lam Gam)` (`integral_abs_Zsteer_le`).
-/

public section

noncomputable section

open Set MeasureTheory intervalIntegral

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1SteerMass

/-- The profile facts of the steer: `eta` is a continuous monotone step from `0` to `1` on `[0, 1]`,
and `eta2` is a continuous nonnegative bump supported in `(0, 1)` with mass `1`. -/
structure ProfileFacts (pr : SteerProfiles) : Prop where
  /-- The ramp profile is continuous on the real line. -/
  eta_cont : Continuous pr.eta
  /-- The ramp profile is nondecreasing. -/
  eta_mono : Monotone pr.eta
  /-- The ramp profile is zero at and before time zero. -/
  eta_zero : ∀ t : ℝ, t ≤ 0 → pr.eta t = 0
  /-- The ramp profile is one at and after time one. -/
  eta_one : ∀ t : ℝ, 1 ≤ t → pr.eta t = 1
  /-- The kick profile is continuous on the real line. -/
  eta2_cont : Continuous pr.eta2
  /-- The kick profile is everywhere nonnegative. -/
  eta2_nonneg : ∀ y : ℝ, 0 ≤ pr.eta2 y
  /-- The closed support of the kick profile lies strictly inside `(0,1)`. -/
  eta2_support : tsupport pr.eta2 ⊆ Ioo 0 1
  /-- The kick profile has total integral one over the real line. -/
  eta2_integral : ∫ y : ℝ, pr.eta2 y = 1

namespace ProfileFacts

/-- Under the profile facts, `eta` takes values in `[0, 1]`. -/
theorem eta_range {pr : SteerProfiles} (h : ProfileFacts pr) (y : ℝ) :
    0 ≤ pr.eta y ∧ pr.eta y ≤ 1 := by
  rcases le_or_gt y 0 with hy | hy
  · rw [h.eta_zero y hy]; exact ⟨le_rfl, zero_le_one⟩
  rcases le_or_gt 1 y with hy1 | hy1
  · rw [h.eta_one y hy1]; exact ⟨zero_le_one, le_rfl⟩
  exact ⟨(h.eta_zero 0 le_rfl).symm.le.trans (h.eta_mono hy.le),
    (h.eta_mono hy1.le).trans (h.eta_one 1 le_rfl).le⟩

/-- Under the profile facts, `eta2` vanishes off `(0, 1)`. -/
theorem eta2_eq_zero {pr : SteerProfiles} (h : ProfileFacts pr) {y : ℝ} (hy : y ∉ Ioo (0 : ℝ) 1) :
    pr.eta2 y = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (h.eta2_support hm))

/-- Under the profile facts, `∫_0^1 eta2 = 1`. -/
private theorem intervalIntegral_eta2 {pr : SteerProfiles} (h : ProfileFacts pr) :
    ∫ y in (0 : ℝ)..1, pr.eta2 y = 1 := by
  rw [integral_eq_integral_of_support_subset, h.eta2_integral]
  exact ((subset_tsupport _).trans h.eta2_support).trans Ioo_subset_Ioc_self

/-- An admissible design has steer profiles with the profile facts. -/
theorem of_admissible {D : DesignParams} (hA : D.Admissible) :
    ProfileFacts ⟨D.eta, D.eta2⟩ where
  eta_cont := hA.eta_smooth.continuous
  eta_mono := hA.eta_mono
  eta_zero := hA.eta_zero
  eta_one := hA.eta_one
  eta2_cont := hA.eta2_smooth.continuous
  eta2_nonneg := hA.eta2_nonneg
  eta2_support := hA.eta2_support
  eta2_integral := hA.eta2_integral

end ProfileFacts

/-- `Zsteer` is continuous. -/
theorem continuous_Zsteer {pr : SteerProfiles} (h : ProfileFacts pr) (c : StageClock)
    (F : StageFrozen) : Continuous (StageField.Zsteer pr c F) := by
  unfold StageField.Zsteer
  have h1 := h.eta_cont
  have h2 := h.eta2_cont
  fun_prop

/-- During the first clock unit of the steer, `Zsteer = z1 (1 - eta (Gam (t - t1)))`. -/
theorem Zsteer_eq_first {pr : SteerProfiles} (h : ProfileFacts pr) {c : StageClock}
    (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) (F : StageFrozen) {t : ℝ} (ht : t ≤ F.t1 + 1 / c.Gam) :
    StageField.Zsteer pr c F t = F.z1 * (1 - pr.eta (c.Gam * (t - F.t1))) := by
  have hy : c.Lam * (c.Gam * (t - F.t1) - 1) ≤ 0 := by
    have h1 : c.Gam * (t - F.t1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 ht) hΓ.le
      rwa [mul_one_div, div_self hΓ.ne'] at this
    exact mul_nonpos_of_nonneg_of_nonpos hΛ.le (by linarith)
  have hz : pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)) = 0 :=
    h.eta2_eq_zero (fun hm ↦ absurd hm.1 (not_lt.2 hy))
  rw [StageField.Zsteer, hz, mul_zero, sub_zero]

/-- During the first clock unit, `|Zsteer| ≤ |z1|`. -/
theorem abs_Zsteer_le_first {pr : SteerProfiles} (h : ProfileFacts pr) {c : StageClock}
    (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) (F : StageFrozen) {t : ℝ} (ht : t ≤ F.t1 + 1 / c.Gam) :
    |StageField.Zsteer pr c F t| ≤ |F.z1| := by
  rw [Zsteer_eq_first h hΓ hΛ F ht, abs_mul]
  obtain ⟨h0, h1⟩ := h.eta_range (c.Gam * (t - F.t1))
  have : |1 - pr.eta (c.Gam * (t - F.t1))| ≤ 1 := by grind
  exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans (mul_one _).le

/-- During the kick, `Zsteer = -lam chi1 eta2 (Lam (Gam (t - t1) - 1))`. -/
theorem Zsteer_eq_dip {pr : SteerProfiles} (h : ProfileFacts pr) {c : StageClock}
    (hΓ : 0 < c.Gam) (F : StageFrozen) {t : ℝ} (ht : F.t1 + 1 / c.Gam ≤ t) :
    StageField.Zsteer pr c F t =
      -(F.lam * F.chi1 * pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1))) := by
  have h1 : 1 ≤ c.Gam * (t - F.t1) := by
    have := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.2 ht) hΓ.le
    rwa [mul_one_div, div_self hΓ.ne'] at this
  rw [StageField.Zsteer, h.eta_one _ h1, sub_self, mul_zero, zero_sub]

/-- The rescaled kick bump has integral `1 / (Lam Gam)` over the kick. -/
private theorem integral_eta2_dip {pr : SteerProfiles} (h : ProfileFacts pr) {c : StageClock}
    (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) (F : StageFrozen) :
    ∫ t in (F.t1 + 1 / c.Gam)..(F.t1 + (1 + 1 / c.Lam) / c.Gam),
        pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)) = (c.Lam * c.Gam)⁻¹ := by
  have hΓ0 : c.Gam ≠ 0 := hΓ.ne'
  have hΛ0 : c.Lam ≠ 0 := hΛ.ne'
  have hc : c.Lam * c.Gam ≠ 0 := mul_ne_zero hΛ0 hΓ0
  have hre : ∀ t : ℝ, c.Lam * (c.Gam * (t - F.t1) - 1) =
      c.Lam * c.Gam * t + (-(c.Lam * c.Gam * F.t1) - c.Lam) := fun t ↦ by ring
  simp_rw [hre]
  rw [integral_comp_mul_add _ hc, smul_eq_mul]
  have ha : c.Lam * c.Gam * (F.t1 + 1 / c.Gam) + (-(c.Lam * c.Gam * F.t1) - c.Lam) = 0 := by grind
  have hb : c.Lam * c.Gam * (F.t1 + (1 + 1 / c.Lam) / c.Gam) +
      (-(c.Lam * c.Gam * F.t1) - c.Lam) = 1 := by
    grind
  rw [ha, hb, h.intervalIntegral_eta2, mul_one]

/-- The integral of `|Zsteer|` over the first clock unit is at most `|z1| / Gam`. -/
private theorem integral_abs_Zsteer_first_le {pr : SteerProfiles} (h : ProfileFacts pr)
    {c : StageClock} (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) (F : StageFrozen) :
    ∫ t in F.t1..(F.t1 + 1 / c.Gam), |StageField.Zsteer pr c F t| ≤ |F.z1| / c.Gam := by
  have hle : F.t1 ≤ F.t1 + 1 / c.Gam := by cas
  have hcont := (continuous_Zsteer h c F).abs
  calc ∫ t in F.t1..(F.t1 + 1 / c.Gam), |StageField.Zsteer pr c F t|
      ≤ ∫ _ in F.t1..(F.t1 + 1 / c.Gam), |F.z1| :=
        integral_mono_on hle (hcont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          (fun t ht ↦ abs_Zsteer_le_first h hΓ hΛ F ht.2)
    _ = |F.z1| / c.Gam := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        ring

/-- The integral of `|Zsteer|` over the kick is `|lam| |chi1| / (Lam Gam)`. -/
private theorem integral_abs_Zsteer_dip {pr : SteerProfiles} (h : ProfileFacts pr) {c : StageClock}
    (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) (F : StageFrozen) :
    ∫ t in (F.t1 + 1 / c.Gam)..(F.t1 + (1 + 1 / c.Lam) / c.Gam), |StageField.Zsteer pr c F t| =
      |F.lam| * |F.chi1| * (c.Lam * c.Gam)⁻¹ := by
  have heq : EqOn (fun t ↦ |StageField.Zsteer pr c F t|)
      (fun t ↦ |F.lam| * |F.chi1| * pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1)))
      (uIcc (F.t1 + 1 / c.Gam) (F.t1 + (1 + 1 / c.Lam) / c.Gam)) := by
    intro t ht
    have hlo : F.t1 + 1 / c.Gam ≤ t := by
      have hmono : F.t1 + 1 / c.Gam ≤ F.t1 + (1 + 1 / c.Lam) / c.Gam := by
        have : 1 / c.Gam ≤ (1 + 1 / c.Lam) / c.Gam :=
          div_le_div_of_nonneg_right (by linarith [one_div_pos.2 hΛ]) hΓ.le
        linarith
      rw [uIcc_of_le hmono] at ht
      exact ht.1
    simp only
    rw [Zsteer_eq_dip h hΓ F hlo, abs_neg, abs_mul, abs_mul, abs_of_nonneg (h.eta2_nonneg _)]
  rw [integral_congr heq, intervalIntegral.integral_const_mul, integral_eta2_dip h hΓ hΛ F]

/-- The integral of `|Zsteer|` over the whole steer is at most
`|z1| / Gam + |lam| |chi1| / (Lam Gam)`. -/
private theorem integral_abs_Zsteer_le {pr : SteerProfiles} (h : ProfileFacts pr) {c : StageClock}
    (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) {F : StageFrozen}
    (htb : F.tb = F.t1 + (1 + 1 / c.Lam) / c.Gam) :
    ∫ t in F.t1..F.tb, |StageField.Zsteer pr c F t| ≤
      |F.z1| / c.Gam + |F.lam| * |F.chi1| / (c.Lam * c.Gam) := by
  have hcont := (continuous_Zsteer h c F).abs
  rw [htb, ← integral_add_adjacent_intervals (b := F.t1 + 1 / c.Gam)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    integral_abs_Zsteer_dip h hΓ hΛ F, ← div_eq_mul_inv]
  have := integral_abs_Zsteer_first_le h hΓ hΛ F
  linarith

/-- `∫_ta^tb |Γ| = Γ (tb - ta)` for `Γ ≥ 0`. -/
theorem integral_abs_const {Γ ta tb : ℝ} (hΓ : 0 ≤ Γ) :
    ∫ _ in ta..tb, |Γ| = Γ * (tb - ta) := by cas

/-- With `|lam| ≤ cL sin s` and `|chi1| ≤ 1`, the integral of `|σ₀ f|` from `ta` to `tb`, where `f`
is `sin s` before `t1` and `Zsteer` after, is at most `2 + cL / Lam`. -/
theorem integral_abs_bhat_le_of_abs_lam {pr : SteerProfiles} (h : ProfileFacts pr) {c : StageClock}
    (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) {F : StageFrozen} {σ₀ s cL ta : ℝ} (hσ : 0 < σ₀)
    (hsin : 0 < Real.sin s) (hrate : c.Gam = σ₀ * Real.sin s) (hta : F.t1 = ta + 1 / c.Gam)
    (htb : F.tb = F.t1 + (1 + 1 / c.Lam) / c.Gam) (hz1 : |F.z1| ≤ Real.sin s)
    (hlam : |F.lam| ≤ cL * Real.sin s) (hchi : |F.chi1| ≤ 1) (hcL : 0 ≤ cL) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc ta F.tb)) (hf1 : ∀ t ∈ Icc ta F.t1, f t = Real.sin s)
    (hf2 : ∀ t ∈ Icc F.t1 F.tb, f t = StageField.Zsteer pr c F t) :
    ∫ t in ta..F.tb, |σ₀ * f t| ≤ 2 + cL / c.Lam := by
  have h01 : ta ≤ F.t1 := by rw [hta]; linarith [one_div_pos.2 hΓ]
  have h12 : F.t1 ≤ F.tb := by
    rw [htb]
    have : 0 ≤ (1 + 1 / c.Lam) / c.Gam := div_nonneg (by linarith [one_div_pos.2 hΛ]) hΓ.le
    linarith
  have hint : ∀ a b, a ≤ b → Icc a b ⊆ Icc ta F.tb →
      IntervalIntegrable (fun t ↦ |σ₀ * f t|) volume a b := by
    intro a b hab hsub
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ((continuousOn_const.mul hfc).abs).mono hsub
  have hI1 : ∫ t in ta..F.t1, |σ₀ * f t| = 1 := by
    rw [integral_congr (g := fun _ ↦ σ₀ * Real.sin s) ?_, intervalIntegral.integral_const,
      smul_eq_mul, hta, hrate]
    · field_simp
      ring
    · intro t ht
      rw [uIcc_of_le h01] at ht
      simp only
      rw [hf1 t ht, abs_of_nonneg (mul_nonneg hσ.le hsin.le)]
  have hI2 : ∫ t in F.t1..F.tb, |σ₀ * f t| ≤ 1 + cL / c.Lam := by
    rw [integral_congr (g := fun t ↦ σ₀ * |StageField.Zsteer pr c F t|) ?_,
      intervalIntegral.integral_const_mul]
    · have hZ := integral_abs_Zsteer_le h hΓ hΛ htb
      have hb1 : σ₀ * (|F.z1| / c.Gam) ≤ 1 := by
        rw [hrate]
        have := mul_le_mul_of_nonneg_left hz1 hσ.le
        rw [mul_div_assoc']
        exact (div_le_one (mul_pos hσ hsin)).2 this
      have hb2 : σ₀ * (|F.lam| * |F.chi1| / (c.Lam * c.Gam)) ≤ cL / c.Lam := by
        have hnum : |F.lam| * |F.chi1| ≤ cL * Real.sin s * 1 :=
          mul_le_mul hlam hchi (abs_nonneg _) (mul_nonneg hcL hsin.le)
        have hσ0 : σ₀ ≠ 0 := hσ.ne'
        have hs0 : Real.sin s ≠ 0 := hsin.ne'
        have hΛ0 : c.Lam ≠ 0 := hΛ.ne'
        have hX : σ₀ * (|F.lam| * |F.chi1| / (c.Lam * c.Gam)) =
            |F.lam| * |F.chi1| / (c.Lam * Real.sin s) := by grind
        have hY : cL / c.Lam * (c.Lam * Real.sin s) = cL * Real.sin s := by grind
        rw [hX, div_le_iff₀ (mul_pos hΛ hsin), hY]
        linarith
      calc σ₀ * ∫ t in F.t1..F.tb, |StageField.Zsteer pr c F t|
          ≤ σ₀ * (|F.z1| / c.Gam + |F.lam| * |F.chi1| / (c.Lam * c.Gam)) :=
            mul_le_mul_of_nonneg_left hZ hσ.le
        _ ≤ 1 + cL / c.Lam := by rw [mul_add]; exact add_le_add hb1 hb2
    · intro t ht
      rw [uIcc_of_le h12] at ht
      simp only
      rw [hf2 t ht, abs_mul, abs_of_pos hσ]
  rw [← integral_add_adjacent_intervals (b := F.t1)
    (hint _ _ h01 (Icc_subset_Icc le_rfl h12)) (hint _ _ h12 (Icc_subset_Icc h01 le_rfl)), hI1]
  linarith

end Stage1SteerMass
end StageAux
end Skeleton
end AffineCore
