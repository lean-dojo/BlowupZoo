/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.TopPairSigns
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
public import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# Signs of the top pair during the steer

On the steer the horizontal component of the top covector follows `ZsteerAt`, which stays
nonnegative during the first unit of model time and is at most `lam chiOne H2` in size during the
dip (`ZsteerAt_nonneg_first`, `abs_ZsteerAt_le_dip`). With these, `top_signs` uses the sign lemmas
of `AffineCore.Framework.ODE.TopPairSigns` to show that the top amplitude stays negative, the slope
`Omega / Theta` stays positive during the first unit, and during the dip it drops at most to
`-cf tan(kf (t' - t₁'))`, where `t₁' = tOne + 1/Γ`. The last lemmas evaluate this floor for the
steer letters.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerSigns

open SkeletonReadout AffineCore.StageAnalysis SteerClosedFacts

/-- If `eta ≤ 1`, `eta2` vanishes on `(-∞, 0]` and `(ζ_0)(tOne) ≥ 0`, the steering curve is
nonnegative up to `tOne + 1/Γ`. -/
private theorem ZsteerAt_nonneg_first (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) {lam t : ℝ} (hη1 : ∀ y : ℝ, P.eta y ≤ 1) (hη2 : ∀ y : ℝ, y ≤ 0 → P.eta2 y = 0)
    (hΓ : 0 < S.Gam P N1 k m) (hΛ : 0 ≤ SkeletonReadout.Lam P N1 k m)
    (hz : 0 ≤ (S.zeta m (S.tOne m)) 0) (ht : t ≤ S.tOne m + (S.Gam P N1 k m)⁻¹) :
    0 ≤ S.ZsteerAt P N1 k m lam t := by
  unfold SkeletonReadout.ZsteerAt
  have harg : SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m * (t - S.tOne m - (S.Gam P N1 k m)⁻¹)
      ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hΛ hΓ.le) (by linarith)
  rw [hη2 _ harg, mul_zero, sub_zero]
  exact mul_nonneg hz (by linarith [hη1 (S.Gam P N1 k m * (t - S.tOne m))])

/-- If `eta = 1` from `1` on and `|eta2| ≤ H2`, then from `tOne + 1/Γ` on the steering curve is at
most `lam chiOne H2` in size. -/
private theorem abs_ZsteerAt_le_dip (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) {lam t H2 : ℝ} (hη : ∀ y : ℝ, 1 ≤ y → P.eta y = 1)
    (hH2 : ∀ y : ℝ, |P.eta2 y| ≤ H2) (hΓ : 0 < S.Gam P N1 k m) (hlam : 0 ≤ lam)
    (ht : S.tOne m + (S.Gam P N1 k m)⁻¹ ≤ t) :
    |S.ZsteerAt P N1 k m lam t| ≤ lam * chiOne S m * H2 := by
  unfold SkeletonReadout.ZsteerAt chiOne
  have h1 : 1 ≤ S.Gam P N1 k m * (t - S.tOne m) := by
    have := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.2 ht) hΓ.le
    rwa [mul_inv_cancel₀ hΓ.ne'] at this
  rw [hη _ h1, sub_self, mul_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg hlam,
    abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hH2 _) (mul_nonneg hlam (norm_nonneg _))

/-- The signs of the top pair on the steer `[tOne, t']` of a family member. Under the steer facts,
the steer prescription for `ζ_0` with `ζ_0(tOne) ≥ 0`, `Theta < 0` and `Omega < 0` at `tOne`,
`a > 0`, `cf a ≤ kf` during the dip, `kf (t' - t₁') < π/2` and `N lamMax chiOne H2 ≤ cf kf`:
`Theta < 0` and `Pamp > 0` throughout, the slope is positive during the first unit of model time,
and during the dip the slope is at least `-cf tan(kf (t' - t₁'))` with `t₁' = tOne + 1/Γ`. -/
theorem top_signs (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    {εs lam t' : ℝ} (hF : SteerFacts W P εs N1 k n lam t')
    (hη1 : ∀ y : ℝ, P.eta y ≤ 1) (hηone : ∀ y : ℝ, 1 ≤ y → P.eta y = 1)
    (hη2 : ∀ y : ℝ, y ≤ 0 → P.eta2 y = 0) (hH2 : ∀ y : ℝ, |P.eta2 y| ≤ P.H2)
    (hsteer : ∀ t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      ((Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t) 0 =
        (Protocol.familyReadout W P N1 k (n + 1) lam).ZsteerAt P N1 k (n + 1) lam t)
    (hz1 : 0 ≤ ((Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1)
      (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n)) 0)
    (hΘ1 : (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1)
      (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) < 0)
    (hΩ1 : (Protocol.familyReadout W P N1 k (n + 1) lam).Omega (n + 1)
      (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) < 0)
    (hac0 : ∀ t ∈ Ioo (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      0 < (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t)
    {kf cf : ℝ} (hkf : 0 < kf) (hcf : 0 < cf)
    (hlen : kf * (t' - (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n +
      ((Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1))⁻¹)) < Real.pi / 2)
    (hac : ∀ t ∈ Ioo (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n +
          ((Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1))⁻¹ < t →
        cf * (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t ≤ kf)
    (hN : 0 ≤ N P N1 (n + 1))
    (hbc : N P N1 (n + 1) * ((Protocol.familyReadout W P N1 k (n + 1) lam).lamMax P N1 k (n + 1) *
      chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) * P.H2) ≤ cf * kf) :
    ∀ t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1) t < 0 ∧
      0 < (Protocol.familyReadout W P N1 k (n + 1) lam).Pamp (n + 1) t ∧
      ((Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) *
          (t - Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) ≤ 1 →
        0 < (Protocol.familyReadout W P N1 k (n + 1) lam).slope (n + 1) t) ∧
      (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n +
          ((Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1))⁻¹ ≤ t →
        -(cf * Real.tan (kf * (t' - (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n +
          ((Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1))⁻¹)))) ≤
          (Protocol.familyReadout W P N1 k (n + 1) lam).slope (n + 1) t) := by
  set Sf := Protocol.familyReadout W P N1 k (n + 1) lam
  set t₁ := Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n
  set Γ := Sf.Gam P N1 k (n + 1)
  have hΓ : 0 < Γ := hF.Gam_pos
  have ht1S : Sf.tOne (n + 1) = t₁ := hF.tOne_eq
  set s := min t' (t₁ + Γ⁻¹) with hs
  have hs1 : t₁ ≤ s := le_min hF.tOne_le (le_add_of_nonneg_right (inv_pos.2 hΓ).le)
  have hs2 : s ≤ t' := min_le_left _ _
  have hwin : ∀ t ∈ Ioo t₁ t', t ∈ Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) :=
    fun t ht ↦ ⟨hF.tIn_le_tOne.trans_lt ht.1, ht.2.trans_le hF.le_tB⟩
  have hsub : Icc t₁ t' ⊆ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) :=
    Icc_subset_Icc hF.tIn_le_tOne hF.le_tB
  have hcont := ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k lam hF.sol (Fin.last n)
  simp only [Fin.val_last] at hcont
  have hΘc : ContinuousOn (fun τ ↦ Sf.Theta (n + 1) τ) (Icc t₁ t') := hcont.2.mono hsub
  have hΩc : ContinuousOn (fun τ ↦ Sf.Omega (n + 1) τ) (Icc t₁ t') := hcont.1.mono hsub
  have hΘd : ∀ t ∈ Ioo t₁ t', HasDerivAt (fun τ ↦ Sf.Theta (n + 1) τ)
      (Sf.acoef P N1 k (n + 1) t * Sf.Omega (n + 1) t) t :=
    fun t ht ↦ hF.hasDerivAt_Theta_top ht
  have hΩd : ∀ t ∈ Ioo t₁ t', HasDerivAt (fun τ ↦ Sf.Omega (n + 1) τ)
      (Sf.bcoef P N1 (n + 1) t * Sf.Theta (n + 1) t) t := by
    intro t ht
    have h := ReadoutAlong.familyReadout_hasDerivAt_Omega W P N1 k lam hF.sol (Fin.last n)
      (hwin t ht)
    simpa [Fin.val_last] using h
  have hb : ∀ t ∈ Icc t₁ t',
      Sf.bcoef P N1 (n + 1) t = N P N1 (n + 1) * Sf.ZsteerAt P N1 k (n + 1) lam t := by
    intro t ht
    unfold SkeletonReadout.bcoef
    rw [hsteer t ht]
  have hΛ : 0 ≤ SkeletonReadout.Lam P N1 k (n + 1) := hF.Lam_pos.le
  have hz1' : 0 ≤ (Sf.zeta (n + 1) (Sf.tOne (n + 1))) 0 := by rw [ht1S]; exact hz1
  have hbr : ∀ t ∈ Ioo t₁ s, 0 ≤ Sf.bcoef P N1 (n + 1) t := by
    intro t ht
    have htI : t ∈ Icc t₁ t' := ⟨ht.1.le, (ht.2.trans_le hs2).le⟩
    rw [hb t htI]
    refine mul_nonneg hN (ZsteerAt_nonneg_first Sf P N1 k (n + 1) hη1 hη2 hΓ hΛ hz1' ?_)
    rw [ht1S]; exact ht.2.le.trans (min_le_right _ _)
  have hbd : ∀ t ∈ Ioo s t', |Sf.bcoef P N1 (n + 1) t| ≤ cf * kf := by
    intro t ht
    have htI : t ∈ Icc t₁ t' := ⟨hs1.trans ht.1.le, ht.2.le⟩
    rw [hb t htI, abs_mul, abs_of_nonneg hN]
    have hsd : t₁ + Γ⁻¹ ≤ t := by
      rcases le_total t' (t₁ + Γ⁻¹) with h | h
      · exact absurd (lt_of_lt_of_le ht.2 (by rw [hs, min_eq_left h] at ht; exact ht.1.le))
          (lt_irrefl _)
      · rw [hs, min_eq_right h] at ht; exact ht.1.le
    have hZ := abs_ZsteerAt_le_dip Sf P N1 k (n + 1) (t := t) (H2 := P.H2) hηone hH2 hΓ
      hF.lam_mem.1 (by rw [ht1S]; exact hsd)
    refine le_trans (mul_le_mul_of_nonneg_left hZ hN) (le_trans ?_ hbc)
    have hmax : lam ≤ Sf.lamMax P N1 k (n + 1) := by
      have h2 := hF.lam_mem.2
      have he : Sf.lamMax P N1 k (n + 1) =
          (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).lamMax :=
        ReadoutDict.readout_lamMax_succ W P N1 k n
      rw [he]; exact h2
    have hc0 : 0 ≤ chiOne Sf (n + 1) * P.H2 :=
      mul_nonneg (norm_nonneg _) (le_trans (abs_nonneg _) (hH2 0))
    nlinarith [mul_le_mul_of_nonneg_right hmax hc0, hN]
  have hlen' : kf * (t' - s) < Real.pi / 2 := by
    rcases le_total t' (t₁ + Γ⁻¹) with h | h
    · rw [hs, min_eq_left h, sub_self, mul_zero]; exact div_pos Real.pi_pos two_pos
    · rw [hs, min_eq_right h]; exact hlen
  have hΘ1' : Sf.Theta (n + 1) t₁ < 0 := hΘ1
  have hΩ1' : Sf.Omega (n + 1) t₁ < 0 := hΩ1
  obtain ⟨hA, hB, hC⟩ := ODE.top_pair_signs' hs1 hs2 hΘc hΩc hΘd hΩd hac0 hbr hkf hcf hlen'
    (fun t ht ↦ hac t ⟨hs1.trans_lt ht.1, ht.2⟩ (by
      rcases le_total t' (t₁ + Γ⁻¹) with h | h
      · exact absurd (lt_of_lt_of_le ht.2 (by rw [hs, min_eq_left h] at ht; exact ht.1.le))
          (lt_irrefl _)
      · rw [hs, min_eq_right h] at ht; exact ht.1))
    hbd hΘ1' hΩ1'
  obtain ⟨hA0, -, -⟩ := ODE.top_pair_signs hs1 hs2 hΘc hΩc hΘd hΩd hac0 hbr hkf hcf hlen'
    (fun t ht ↦ hac t ⟨hs1.trans_lt ht.1, ht.2⟩ (by
      rcases le_total t' (t₁ + Γ⁻¹) with h | h
      · exact absurd (lt_of_lt_of_le ht.2 (by rw [hs, min_eq_left h] at ht; exact ht.1.le))
          (lt_irrefl _)
      · rw [hs, min_eq_right h] at ht; exact ht.1))
    hbd hΘ1' hΩ1'
  intro t ht
  refine ⟨hA0 t ht, hA t ht, fun hramp ↦ ?_, fun hdip ↦ ?_⟩
  · have hts : t ≤ s := by
      refine le_min ht.2 ?_
      have := mul_le_mul_of_nonneg_left hramp (inv_pos.2 hΓ).le
      rw [← mul_assoc, inv_mul_cancel₀ hΓ.ne', one_mul, mul_one] at this
      linarith
    exact hB t ⟨ht.1, hts⟩
  · have hst : s ≤ t := (min_le_right _ _).trans hdip
    have h := hC t ⟨hst, ht.2⟩
    refine le_trans ?_ h
    have hs' : s = t₁ + Γ⁻¹ := by rw [hs, min_eq_right (hdip.trans ht.2)]
    rw [hs']

/-- `tan y ≤ y (1 + y^2)` for `0 ≤ y ≤ 1`. -/
private theorem tan_le_mul_one_add_sq {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.tan y ≤ y * (1 + y ^ 2) := by
  have hcos0 : 1 - y ^ 2 / 2 ≤ Real.cos y := Real.one_sub_sq_div_two_le_cos
  have hcpos : 0 < Real.cos y := by nlinarith
  have hsin : Real.sin y ≤ y := Real.sin_le h0
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcpos]
  have h2 : y * (1 + y ^ 2) * (1 - y ^ 2 / 2) ≤ y * (1 + y ^ 2) * Real.cos y :=
    mul_le_mul_of_nonneg_left hcos0 (by positivity)
  have h3 : y ≤ y * (1 + y ^ 2) * (1 - y ^ 2 / 2) := by
    have : 0 ≤ y * (y ^ 2 * (1 - y ^ 2)) := by
      have : y ^ 2 ≤ 1 := by nlinarith
      positivity
    nlinarith
  linarith

/-- Arithmetic for the dip floor: with `A cLam H2 / L ≤ 1/2` and `0 ≤ ℓ' ≤ 1/(L σ κ₀)`, the scaled
floor `σ sqrt(b/a) tan(sqrt(ab) ℓ') / (N χ₁)`, for the coefficients `a` and `b` of the dip, is at
most `cLam H2 (1 + A cLam H2 / L)`. -/
theorem dip_slope_floor {σ N χ₁ cLam H2 L κ₀ A ℓ' : ℝ} (hσ : 0 < σ) (hN : 0 < N) (hχ : 0 < χ₁)
    (hc : 0 < cLam) (hH : 0 < H2) (hL : 0 < L) (hκ : 0 < κ₀) (hA : 0 < A)
    (hsmall : A * cLam * H2 / L ≤ 1 / 2) (hℓ0 : 0 ≤ ℓ') (hℓ : ℓ' ≤ (L * (σ * κ₀))⁻¹) :
    σ * (Real.sqrt (N * (cLam * L * κ₀) * χ₁ * H2 / (A * σ ^ 2 * κ₀ / (N * χ₁))) *
        Real.tan (Real.sqrt (A * σ ^ 2 * κ₀ / (N * χ₁) * (N * (cLam * L * κ₀) * χ₁ * H2)) * ℓ')) /
      (N * χ₁) ≤ cLam * H2 * (1 + A * cLam * H2 / L) := by
  set abar := A * σ ^ 2 * κ₀ / (N * χ₁) with ha
  set bbar := N * (cLam * L * κ₀) * χ₁ * H2 with hb
  set kf := Real.sqrt (abar * bbar) with hk
  set cf := Real.sqrt (bbar / abar) with hcf
  set ℓ := (L * (σ * κ₀))⁻¹ with hℓdef
  have ha0 : 0 < abar := by rw [ha]; positivity
  have hb0 : 0 < bbar := by rw [hb]; positivity
  have hkf0 : 0 ≤ kf := Real.sqrt_nonneg _
  have hcf0 : 0 ≤ cf := Real.sqrt_nonneg _
  have hℓpos : 0 < ℓ := by rw [hℓdef]; positivity
  have hck : cf * kf = bbar := by
    rw [hcf, hk, ← Real.sqrt_mul (div_pos hb0 ha0).le]
    have : bbar / abar * (abar * bbar) = bbar * bbar := by field_simp
    rw [this, Real.sqrt_mul_self hb0.le]
  have hk2 : kf ^ 2 = abar * bbar := by rw [hk, Real.sq_sqrt (mul_pos ha0 hb0).le]
  have hY2 : (kf * ℓ) ^ 2 = A * cLam * H2 / L := by grind
  have hY0 : 0 ≤ kf * ℓ := mul_nonneg hkf0 hℓpos.le
  have hY1 : kf * ℓ ≤ 1 := by nlinarith [hY2, hsmall]
  have hy0 : 0 ≤ kf * ℓ' := mul_nonneg hkf0 hℓ0
  have hy1 : kf * ℓ' ≤ kf * ℓ := mul_le_mul_of_nonneg_left hℓ hkf0
  have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have htan1 : Real.tan (kf * ℓ') ≤ Real.tan (kf * ℓ) := by
    apply Real.strictMonoOn_tan.monotoneOn
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact hy1
  have htan2 : Real.tan (kf * ℓ) ≤ kf * ℓ * (1 + (kf * ℓ) ^ 2) := tan_le_mul_one_add_sq hY0 hY1
  have htan : Real.tan (kf * ℓ') ≤ kf * ℓ * (1 + A * cLam * H2 / L) := by
    rw [← hY2]; exact htan1.trans htan2
  have hNχ : 0 < N * χ₁ := mul_pos hN hχ
  calc σ * (cf * Real.tan (kf * ℓ')) / (N * χ₁)
      ≤ σ * (cf * (kf * ℓ * (1 + A * cLam * H2 / L))) / (N * χ₁) := by
        apply div_le_div_of_nonneg_right _ hNχ.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htan hcf0) hσ.le
    _ = σ * (cf * kf) * ℓ * (1 + A * cLam * H2 / L) / (N * χ₁) := by ring
    _ = cLam * H2 * (1 + A * cLam * H2 / L) := by
        rw [hck, hb, hℓdef]
        field_simp

/-- With `A cLam H2 / L ≤ 1/2`, the angle `sqrt(ab) / (L σ κ₀)` of the dip lies in `[0, 1]`. -/
theorem dip_angle_le_one {σ N χ₁ cLam H2 L κ₀ A : ℝ} (hσ : 0 < σ) (hN : 0 < N) (hχ : 0 < χ₁)
    (hc : 0 < cLam) (hH : 0 < H2) (hL : 0 < L) (hκ : 0 < κ₀) (hA : 0 < A)
    (hsmall : A * cLam * H2 / L ≤ 1 / 2) :
    0 ≤ Real.sqrt (A * σ ^ 2 * κ₀ / (N * χ₁) * (N * (cLam * L * κ₀) * χ₁ * H2)) * (L * (σ * κ₀))⁻¹ ∧
    Real.sqrt (A * σ ^ 2 * κ₀ / (N * χ₁) * (N * (cLam * L * κ₀) * χ₁ * H2)) * (L * (σ * κ₀))⁻¹ ≤
      1 := by
  set kf := Real.sqrt (A * σ ^ 2 * κ₀ / (N * χ₁) * (N * (cLam * L * κ₀) * χ₁ * H2)) with hk
  set ℓ := (L * (σ * κ₀))⁻¹ with hℓdef
  have hkf0 : 0 ≤ kf := Real.sqrt_nonneg _
  have hℓpos : 0 < ℓ := by rw [hℓdef]; positivity
  have hk2 : kf ^ 2 = A * σ ^ 2 * κ₀ / (N * χ₁) * (N * (cLam * L * κ₀) * χ₁ * H2) := by
    rw [hk, Real.sq_sqrt (by positivity)]
  have hY2 : (kf * ℓ) ^ 2 = A * cLam * H2 / L := by
    rw [mul_pow, hk2, hℓdef]
    field_simp
  have hY0 : 0 ≤ kf * ℓ := mul_nonneg hkf0 hℓpos.le
  exact ⟨hY0, by nlinarith [hY2, hsmall]⟩

end SteerSigns
end StageAux
end Skeleton
end AffineCore
