/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.ElementaryBounds

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleAuxS2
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The mass of `ahat` on the hold

`holdMass_of_hypH_sharp` bounds the integral of `|ahat|` of the landed layer over its hold by
`(1 + kHoldMass εs) sin s_m`, from the induction hypothesis `hypH` and the windows of the growth
rate of the next stage. The arithmetic lemmas compare the integral with `sin s`.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace HoldMassLetters

/-- For `0 < x ≤ e ≤ 1/2`, `x ≤ (1 + e) sin x`. -/
private theorem le_one_add_mul_sin {x e : ℝ} (hx : 0 < x) (hxe : x ≤ e) (he : e ≤ 1 / 2) :
    x ≤ (1 + e) * Real.sin x := by
  have hsin : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx
  have h1 : x ^ 3 ≤ x * e ^ 2 := by
    have : x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hx.le hxe 2
    nlinarith
  have h2 : 0 ≤ e - e ^ 2 / 6 - e ^ 3 / 6 := by nlinarith
  have h4 : (1 + e) * (x - x * e ^ 2 / 6) ≥ x := by nlinarith
  nlinarith

/-- For nonnegative `a, b, c, d` with sum at most one,
`(1 + a)(1 + b)(1 + c)(1 + d) ≤ 1 + 2 (a + b + c + d)`. -/
private theorem prod_four_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d ≤ 1) :
    (1 + a) * (1 + b) * (1 + c) * (1 + d) ≤ 1 + 2 * (a + b + c + d) := by
  have pair : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v ≤ 1 → u * v ≤ (u + v) / 4 := by
    intro u v hu hv huv
    have h1 : u * v ≤ (u + v) ^ 2 / 4 := by nlinarith [sq_nonneg (u - v)]
    have h2 : (u + v) ^ 2 ≤ (u + v) * 1 := by nlinarith
    linarith
  have h1 : (1 + a) * (1 + b) ≤ 1 + 5 / 4 * (a + b) := by grind
  have h2 : (1 + c) * (1 + d) ≤ 1 + 5 / 4 * (c + d) := by grind
  have h3 : (a + b) * (c + d) ≤ (a + b + c + d) / 4 := by
    have := pair (a + b) (c + d) (by linarith) (by linarith) (by linarith); linarith
  have h12 : (1 + a) * (1 + b) * ((1 + c) * (1 + d)) ≤
      (1 + 5 / 4 * (a + b)) * (1 + 5 / 4 * (c + d)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith

/-- If `|f|` is bounded by its windows over `[a, b]`, then `∫ |f| ≤ (1 + K e) sin s`. -/
theorem integral_abs_le {f : ℝ → ℝ} {a b Kg Kt Kz K e σpp σp L s s' : ℝ} (hab : a ≤ b)
    (hpt : ∀ t ∈ Icc a b, |f t| ≤ (1 + Kg * e) * (σpp * Real.sin s) / (1 - Kz * e))
    (hlen : b - a ≤ (1 + Kt * e) * (L / (σp * Real.sin s')))
    (hid : s' * σp = L * σpp) (hσp : 0 < σp) (hσpp : 0 < σpp)
    (hsin : 0 < Real.sin s) (hs' : 0 < s') (hs'e : s' ≤ e) (he : e ≤ 1 / 2)
    (hKg : 0 ≤ Kg) (hKt : 0 ≤ Kt) (hKz : 0 ≤ Kz)
    (hsmall : (Kg + Kt + 2 * Kz + 2) * e ≤ 1) (hdom : 2 * (Kg + Kt + 2 * Kz + 2) ≤ K) :
    (∫ t in a..b, |f t|) ≤ (1 + K * e) * Real.sin s := by
  have he0 : 0 ≤ e := hs'.le.trans hs'e
  have hpi := Real.pi_gt_three
  have hsin' : 0 < Real.sin s' := Real.sin_pos_of_pos_of_lt_pi hs' (by linarith)
  have hz : Kz * e ≤ 1 / 2 := by nlinarith
  have hz1 : 0 < 1 - Kz * e := by linarith
  set C := (1 + Kg * e) * (σpp * Real.sin s) / (1 - Kz * e) with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have h1 : (∫ t in a..b, |f t|) ≤ C * (b - a) :=
    ODE.integral_le_of_abs_le_const hab fun t ht ↦ (abs_abs _).trans_le (hpt t ht)
  have hq : σpp * (L / (σp * Real.sin s')) = s' / Real.sin s' := by grind
  have h3 : s' / Real.sin s' ≤ 1 + e := by
    rw [div_le_iff₀ hsin']; exact le_one_add_mul_sin hs' hs'e he
  have h2 : C * (b - a) ≤ (1 + Kg * e) * (1 + Kt * e) * (1 + e) / (1 - Kz * e) * Real.sin s := by
    have := mul_le_mul_of_nonneg_left hlen hC0
    calc C * (b - a) ≤ C * ((1 + Kt * e) * (L / (σp * Real.sin s'))) := this
      _ = (1 + Kg * e) * (1 + Kt * e) / (1 - Kz * e) * Real.sin s *
          (σpp * (L / (σp * Real.sin s'))) := by
          ring
      _ = (1 + Kg * e) * (1 + Kt * e) / (1 - Kz * e) * Real.sin s * (s' / Real.sin s') := by rw [hq]
      _ ≤ (1 + Kg * e) * (1 + Kt * e) / (1 - Kz * e) * Real.sin s * (1 + e) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (1 + Kg * e) * (1 + Kt * e) * (1 + e) / (1 - Kz * e) * Real.sin s := by ring
  have h4 : (1 + Kg * e) * (1 + Kt * e) * (1 + e) / (1 - Kz * e) ≤
      (1 + Kg * e) * (1 + Kt * e) * (1 + 2 * (Kz * e)) * (1 + e) := by
    rw [div_le_iff₀ hz1]
    have hpos : 0 ≤ (1 + Kg * e) * (1 + Kt * e) * (1 + e) := by positivity
    have hinv : 1 ≤ (1 + 2 * (Kz * e)) * (1 - Kz * e) := by
      have hz0 : 0 ≤ Kz * e := by positivity
      have : Kz * e * (Kz * e) ≤ Kz * e * (1 / 2) := mul_le_mul_of_nonneg_left hz hz0
      nlinarith
    nlinarith
  have h5 : (1 + Kg * e) * (1 + Kt * e) * (1 + 2 * (Kz * e)) * (1 + e) ≤ 1 + K * e := by
    have hp := prod_four_le (a := Kg * e) (b := Kt * e) (c := 2 * (Kz * e)) (d := e)
      (by positivity) (by positivity) (by positivity) he0 (by nlinarith)
    have : 2 * (Kg * e + Kt * e + 2 * (Kz * e) + e) ≤ K * e := by nlinarith
    linarith
  calc (∫ t in a..b, |f t|) ≤ C * (b - a) := h1
    _ ≤ (1 + Kg * e) * (1 + Kt * e) * (1 + e) / (1 - Kz * e) * Real.sin s := h2
    _ ≤ (1 + Kg * e) * (1 + Kt * e) * (1 + 2 * (Kz * e)) * (1 + e) * Real.sin s :=
        mul_le_mul_of_nonneg_right h4 hsin.le
    _ ≤ (1 + K * e) * Real.sin s := mul_le_mul_of_nonneg_right h5 hsin.le

/-- The hold mass bound `∫ |ahat| ≤ (1 + kHoldMass εs) sin s_m` from the windows of the hold. -/
theorem holdMass_of_inputs (L : StageAnalysis.StageLetters) (P : DesignParams) (εs N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) {W : StageWindows} {ε : ℝ} (hLv : L.Valid)
    (hSE : StageAnalysis.SmallEnough W L P ε εs) (hεs : 0 ≤ εs) {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hsmall : (Kg + L.kTau + 2 * L.kZetaLen + 2) * εs ≤ 1)
    (hdom : 2 * (Kg + L.kTau + 2 * L.kZetaLen + 2) ≤ L.kHoldMass) (hab : S.tB m ≤ S.tA (m + 1))
    (hgyr : ∀ t ∈ Icc (S.tB m) (S.tA (m + 1)),
      |S.calG P N1 k m t| ≤ (1 + Kg * εs) * (S.sigma (m - 1) ^ 2 * Real.sin (S.sTilt P N1 k m)))
    (hlen : ∀ t ∈ Icc (S.tB m) (S.tA (m + 1)), 1 - L.kZetaLen * εs ≤ ‖S.zeta m t‖)
    (hτ : S.tA (m + 1) - S.tB m ≤
      (1 + L.kTau * εs) * (logGain P N1 k (m + 1) / S.Gam P N1 k (m + 1)))
    (hGam : S.Gam P N1 k (m + 1) = S.sigma m * Real.sin (S.sTilt P N1 k (m + 1)))
    (hid : S.sTilt P N1 k (m + 1) * S.sigma m = logGain P N1 k (m + 1) * S.sigma (m - 1))
    (hσ : 0 < S.sigma m) (hσ' : 0 < S.sigma (m - 1)) (hsin : 0 < Real.sin (S.sTilt P N1 k m))
    (hs' : 0 < S.sTilt P N1 k (m + 1)) (hs'e : S.sTilt P N1 k (m + 1) ≤ εs) :
    (∫ t in (S.tB m)..(S.tA (m + 1)), |S.ahat P N1 k m t|) ≤
      (1 + L.kHoldMass * εs) * Real.sin (S.sTilt P N1 k m) := by
  have hz : L.kZetaLen * εs ≤ 1 / 2 := by
    have h1 : 0 ≤ (Kg + L.kTau + 2) * εs :=
      mul_nonneg (by linarith [hLv.kTau_pos]) hεs
    nlinarith
  have hz1 : 0 < 1 - L.kZetaLen * εs := by linarith
  refine integral_abs_le hab (fun t ht ↦ ?_) (hGam ▸ hτ) hid hσ hσ' hsin hs' hs'e
    hSE.epss_le_half hKg hLv.kTau_pos.le hLv.kZetaLen_pos.le hsmall hdom
  have hζ := hlen t ht
  have hζpos : 0 < ‖S.zeta m t‖ := lt_of_lt_of_le hz1 hζ
  change |S.calG P N1 k m t / (‖S.zeta m t‖ * S.sigma (m - 1))| ≤ _
  rw [abs_div, abs_of_pos (mul_pos hζpos hσ'), div_le_iff₀ (mul_pos hζpos hσ')]
  have hg := hgyr t ht
  have hz2 : (1 - L.kZetaLen * εs) ≠ 0 := hz1.ne'
  have hCz : (1 + Kg * εs) * (S.sigma (m - 1) * Real.sin (S.sTilt P N1 k m)) /
      (1 - L.kZetaLen * εs) *
      ((1 - L.kZetaLen * εs) * S.sigma (m - 1)) =
      (1 + Kg * εs) * (S.sigma (m - 1) ^ 2 * Real.sin (S.sTilt P N1 k m)) := by grind
  calc |S.calG P N1 k m t| ≤
        (1 + Kg * εs) * (S.sigma (m - 1) ^ 2 * Real.sin (S.sTilt P N1 k m)) := hg
    _ = (1 + Kg * εs) * (S.sigma (m - 1) * Real.sin (S.sTilt P N1 k m)) / (1 - L.kZetaLen * εs) *
          ((1 - L.kZetaLen * εs) * S.sigma (m - 1)) := hCz.symm
    _ ≤ (1 + Kg * εs) * (S.sigma (m - 1) * Real.sin (S.sTilt P N1 k m)) / (1 - L.kZetaLen * εs) *
          (‖S.zeta m t‖ * S.sigma (m - 1)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hζ hσ'.le)
        positivity

/-- `hypH` at stage `m + 1` gives the clock law at stage `m`. -/
theorem clockLaw_of_hypH {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hH : StageAnalysis.hypH W L P ε εs N1 k S (m + 1)) : SchedClockLaw W P N1 S.sigma m := by
  refine ⟨hH.1.sigma_zero, fun j hj hjm ↦ ?_⟩
  have hc := hH.1.clock_all j hj (by omega)
  exact ⟨hH.1.sigma_pos j (by omega), hc.1, hc.2⟩

/-- The hold mass bound from `hypH` at stage `m + 1` and the hit window of the next stage. -/
theorem holdMass_of_hypH_sharp {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hLv : L.Valid)
    (hP : P.Admissible) (hεs : 0 < εs) (hSE : StageAnalysis.SmallEnough W L P ε εs)
    (hSF : ScheduleFacts W P εs N1 k S.sigma) (hm : 1 ≤ m)
    (hH : StageAnalysis.hypH W L P ε εs N1 k S (m + 1))
    (hvi : StageAnalysis.HoldLengths W L P ε εs N1 k S (m + 1)) (hab : S.tB m ≤ S.tA (m + 1))
    (haB : S.tA (m + 1) ≤ S.tB (m + 1))
    (hτ : S.tA (m + 1) - S.tB m ≤
      (1 + L.kTau * εs) * (logGain P N1 k (m + 1) / S.Gam P N1 k (m + 1)))
    (hsmall2 : (L.kCalGsharp + L.kTau + 2 * L.kZetaLen + 2) * εs ≤ 1)
    (hdom3 : 2 * (L.kCalGsharp + L.kTau + 2 * L.kZetaLen + 2) ≤ L.kHoldMass) :
    (∫ t in (S.tB m)..(S.tA (m + 1)), |S.ahat P N1 k m t|) ≤
      (1 + L.kHoldMass * εs) * Real.sin (S.sTilt P N1 k m) := by
  have hclk := clockLaw_of_hypH hH
  obtain ⟨-, -, hS3, -⟩ := hSF (m + 1) hclk
  obtain ⟨hs0, hsε, -⟩ := hS3.1 (m + 1) (by omega) le_rfl
  have hσ : 0 < S.sigma m := hH.1.sigma_pos m (by omega)
  have hσ' : 0 < S.sigma (m - 1) := hH.1.sigma_pos (m - 1) (by omega)
  have htilt : S.sTilt P N1 k (m + 1) = tiltAlong P N1 k S.sigma (m + 1) := rfl
  have hGam : S.Gam P N1 k (m + 1) = S.sigma m * Real.sin (S.sTilt P N1 k (m + 1)) := by rfl
  have hid : S.sTilt P N1 k (m + 1) * S.sigma m = logGain P N1 k (m + 1) * S.sigma (m - 1) := by
    have h := ScheduleAuxS2.tilt_mul_clock (m := m + 1) (k := k) hclk (m + 1) (by omega) le_rfl
    rw [htilt]
    simpa using h
  have hpi := Real.pi_gt_three
  have hsin : 0 < Real.sin (S.sTilt P N1 k m) := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have : m = 1 := by omega
      subst this
      have e : S.sTilt P N1 k 1 = P.sStar := by rfl
      rw [e]
      exact Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (by linarith [hP.sStar_lt_one])
    · obtain ⟨hm0, hmε, -⟩ := hS3.1 m h2 (by omega)
      have : S.sTilt P N1 k m ≤ 1 := hmε.trans (hSE.epss_le_half.trans (by norm_num))
      exact Real.sin_pos_of_pos_of_lt_pi hm0 (by linarith)
  have htB : S.tB m = S.tIn (m + 1) := (hH.1.times m hm (by omega)).2.2.2
  have hW : ∀ t ∈ Icc (S.tB m) (S.tA (m + 1)), t ∈ S.Wwin (m + 1) := fun t ht ↦
    ⟨htB ▸ ht.1, ht.2.trans haB⟩
  have hΓm : S.Gam P N1 k m = S.sigma (m - 1) * Real.sin (S.sTilt P N1 k m) := by rfl
  refine holdMass_of_inputs L P εs N1 k S m hLv hSE hεs.le hLv.kCalGsharp_pos.le hsmall2
    hdom3 hab (fun t ht ↦ ?_) (fun t ht ↦ ?_) hτ hGam hid hσ hσ' hsin hs0 hsε
  · obtain ⟨hg0, hg, -⟩ := hvi.2.2 m hm (by omega) t (hW t ht)
    rw [abs_of_pos hg0]
    calc S.calG P N1 k m t ≤ (1 + L.kCalGsharp * εs) * (S.sigma (m - 1) * S.Gam P N1 k m) := hg
      _ = (1 + L.kCalGsharp * εs) * (S.sigma (m - 1) ^ 2 * Real.sin (S.sTilt P N1 k m)) := by grind
  · exact (hvi.2.1 m hm (by omega) t (hW t ht)).1.1

end HoldMassLetters
end StageAux
end Skeleton
end AffineCore
