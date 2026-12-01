/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.CrossStage
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Proofs.SchedS1Closed
import AffineCore.Skeleton.Proofs.SchedS10Closed
import AffineCore.Skeleton.Proofs.SchedS11Closed
import AffineCore.Skeleton.Proofs.SchedS13Closed
import AffineCore.Skeleton.Proofs.SchedS8Closed
import AffineCore.Skeleton.Proofs.SchedS9Closed

/-!
# Lemma 4.18 (b): the clock sums

For `b ≤ Q_m` and `i ≤ m` the clock sum `∑_{l > i} (σ_i/σ_{l-1}) X_l^b` converges and is at most
`(c_unit + c_Q^b) Π_m^b`, the truncated clock sums are at most `c_cross` times `unitTwo`, and so is
`σ_i` times the steering tail after stage `i` (`ClockSumsStatement.proof`). The proof splits each
clock sum at stage `m + 1`: the head uses `X_l ≤ Π_m` and the bound on the clock quotients, and the
tail is dominated by the steering sum of part (a) through the schedule facts `SchedS8` to
`sched_S13`.
-/

public section

noncomputable section
open Finset
open scoped BigOperators

namespace AffineCore.TimeRegularity

namespace ClockSumsStatement

open StageAnalysis StageAnalysis.ReadoutFacts

/-- The clock terms are nonnegative when the scales are positive and the rates nonnegative. -/
theorem clockTerm_nonneg {sig X : ℕ → ℝ} (hsig : ∀ j, 0 < sig j) (hX : ∀ l, 1 ≤ l → 0 ≤ X l)
    (i b l : ℕ) : 0 ≤ clockTerm sig X i b l := by
  unfold clockTerm clockQuot
  split_ifs with h
  · exact mul_nonneg (div_nonneg (hsig i).le (hsig _).le) (pow_nonneg (hX l (by omega)) b)
  · exact le_rfl

/-- The cross terms are nonnegative when the weights and rates are. -/
theorem crossTerm_nonneg {lamStar X : ℕ → ℝ} (hlam : ∀ l, 1 ≤ l → 0 ≤ lamStar l)
    (hX : ∀ l, 1 ≤ l → 0 ≤ X l) (b l : ℕ) : 0 ≤ crossTerm lamStar X b l := by
  unfold crossTerm
  split_ifs with h
  · exact mul_nonneg (hlam l h) (pow_nonneg (hX l h) b)
  · exact le_rfl

/-- A partial sum restricted to `l ≥ i + 1` is at most the sum over `(i, n]`. -/
private theorem sum_range_ite_le_sum_Ioc {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) (i n : ℕ) :
    ∑ l ∈ range n, (if i + 1 ≤ l then f l else 0) ≤ ∑ l ∈ Ioc i n, f l := by
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦ hf l
  simp only [mem_filter, mem_range, mem_Ioc] at hl ⊢
  omega

/-- The clock sum of order `0` converges and is at most `K₁` when every partial sum of the clock
quotients is. -/
private theorem clockSum_zero_le {sig X : ℕ → ℝ} {K₁ : ℝ} (hsig : ∀ j, 0 < sig j)
    (hX : ∀ l, 1 ≤ l → 0 ≤ X l)
    (i : ℕ) (hK : ∀ n, ∑ l ∈ Ioc i n, clockQuot sig i l ≤ K₁) :
    ClockSummable sig X i 0 ∧ clockSum sig X i 0 ≤ K₁ := by
  have h0 := clockTerm_nonneg hsig hX i 0
  have hre : ∀ l, clockTerm sig X i 0 l = (if i + 1 ≤ l then clockQuot sig i l else 0) := fun l ↦ by
    unfold clockTerm; rw [pow_zero, mul_one]
  have hpart : ∀ n, ∑ l ∈ range n, clockTerm sig X i 0 l ≤ K₁ := fun n ↦ by
    simp_rw [hre]
    exact (sum_range_ite_le_sum_Ioc (fun l ↦ div_nonneg (hsig i).le (hsig _).le) i n).trans (hK n)
  exact ⟨summable_of_sum_range_le h0 hpart, Real.tsum_le_of_sum_range_le h0 hpart⟩

/-- The clock sum of order `b`: with the order zero bound `K₁`, `X_l ≤ Π_m` for `l ≤ m + 1`, the
quotient bound `σ-ratio ≤ ε₁₀ λ*_l` for `l ≥ i + 2` and the steering sum bound `Λ_b`, the clock sum
converges and is at most `K₁ Π_m^b + ε₁₀ Λ_b`. -/
private theorem clockSum_le_of_crossSum_le {sig X lamStar : ℕ → ℝ} {Pim K₁ ε₁₀ Λb : ℝ} {m i b : ℕ}
    (hsig : ∀ j, 0 < sig j) (hX : ∀ l, 1 ≤ l → 0 ≤ X l) (hlam : ∀ l, 1 ≤ l → 0 ≤ lamStar l)
    (he : 0 ≤ ε₁₀)
    (hB1 : ClockSummable sig X i 0 ∧ clockSum sig X i 0 ≤ K₁)
    (hB7 : ∀ l, 1 ≤ l → l ≤ m + 1 → X l ≤ Pim)
    (hB10 : ∀ l, i + 2 ≤ l → clockQuot sig i l ≤ ε₁₀ * lamStar l)
    (ha : CrossSummable lamStar X b ∧ crossSum lamStar X b ≤ Λb) (him : i ≤ m) :
    ClockSummable sig X i b ∧ clockSum sig X i b ≤ K₁ * Pim ^ b + ε₁₀ * Λb := by
  have hPim : 0 ≤ Pim := (hX 1 le_rfl).trans (hB7 1 le_rfl (by omega))
  set hd : ℕ → ℝ := fun l ↦ if l ≤ m + 1 then clockTerm sig X i b l else 0 with hhd
  set tl : ℕ → ℝ := fun l ↦ if l ≤ m + 1 then 0 else clockTerm sig X i b l with htl
  have hsplit : (fun l ↦ clockTerm sig X i b l) = fun l ↦ hd l + tl l := by grind
  have hhd0 : ∀ l ∉ range (m + 2), hd l = 0 := fun l hl ↦ by grind
  have hhd_sum : Summable hd := summable_of_ne_finset_zero hhd0
  have hhd_le : ∑' l, hd l ≤ K₁ * Pim ^ b := by
    rw [tsum_eq_sum hhd0]
    have hterm : ∀ l ∈ range (m + 2), hd l ≤ Pim ^ b * clockTerm sig X i 0 l := by
      intro l _
      simp only [hhd]
      unfold clockTerm
      split_ifs with h1 h2
      · rw [pow_zero, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hX l (by omega)) (hB7 l (by omega) h1) b)
          (div_nonneg (hsig i).le (hsig _).le)
      · rw [mul_zero]
      · rw [pow_zero, mul_one]
        exact mul_nonneg (pow_nonneg hPim b) (div_nonneg (hsig i).le (hsig _).le)
      · rw [mul_zero]
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hPim b)
    exact (hB1.1.sum_le_tsum (range (m + 2))
      (fun l _ ↦ clockTerm_nonneg hsig hX i 0 l)).trans hB1.2
  have htl0 : ∀ l, 0 ≤ tl l := fun l ↦ by
    simp only [htl]; split_ifs
    · exact le_rfl
    · exact clockTerm_nonneg hsig hX i b l
  have htl_le : ∀ l, tl l ≤ ε₁₀ * crossTerm lamStar X b l := fun l ↦ by
    simp only [htl]
    split_ifs with h1
    · exact mul_nonneg he (crossTerm_nonneg hlam hX b l)
    · unfold clockTerm crossTerm
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB10 l (by omega)) (pow_nonneg (hX l (by omega)) b)
  have hdom : Summable fun l ↦ ε₁₀ * crossTerm lamStar X b l := ha.1.mul_left ε₁₀
  have htl_sum : Summable tl := Summable.of_nonneg_of_le htl0 htl_le hdom
  have htl_tsum : ∑' l, tl l ≤ ε₁₀ * Λb := by
    refine (htl_sum.tsum_le_tsum htl_le hdom).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ha.2 he
  refine ⟨?_, ?_⟩
  · change Summable fun l ↦ clockTerm sig X i b l
    rw [hsplit]; exact hhd_sum.add htl_sum
  · change ∑' l, clockTerm sig X i b l ≤ _
    rw [hsplit, hhd_sum.tsum_add htl_sum]
    exact add_le_add hhd_le htl_tsum

/-- The inequalities on the Theorem A letters that part (b) uses, for an error `εs`. -/
private def ClockLetterBounds (A : Letters) (εs : ℝ) : Prop :=
  0 ≤ εs ∧ 2 * εs ≤ 1 ∧ 1 ≤ (1 - εs) * A.cUnit ∧ 1 ≤ A.cCross ∧ 2 ≤ A.cQ ∧
    3 - εs ≤ (1 - εs) * (A.cCross * A.cUnit)

/-- `Order` with `0 ≤ εs ≤ 1/4` gives `ClockLetterBounds`. -/
private theorem clockLetterBounds_of_order {A : Letters} {W : StageWindows} {P : DesignParams}
    {εs : ℝ}
    (hA : A.Order W P εs) (h0 : 0 ≤ εs) (h4 : εs ≤ 1 / 4) : ClockLetterBounds A εs := by
  exact ⟨h0, by linarith, hA.cUnit_upper, by linarith [hA.cCross_ge], hA.cQ_ge_two, hA.cross_unit⟩

/-- Part (b) at stage `m` from part (a), the letter inequalities and the schedule bounds on the
clock quotients, the rates and the weights. -/
private theorem clockSums_of_steeringSumBound (A : Letters) (P : DesignParams) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (hLO : ClockLetterBounds A εs) (m : ℕ)
    (ha : SteeringSumBound A P N1 k S m) (hsig : ∀ j, 0 < S.sigma j)
    (hX : ∀ l, 1 ≤ l → 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l)
    (hlam : ∀ l, 1 ≤ l → 0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) l)
    (hS1 : ∀ p n : ℕ, (1 - εs) * (∑ j ∈ Finset.Ioc p n, clockQuot S.sigma p j) ≤ 1)
    (hS8 : ∀ i : ℕ, 1 ≤ i → i ≤ m + 1 →
      rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) i ≤ εs ^ (m + 1 - i) * gaugePi P N1 m)
    (hS9 : ∀ j : ℕ, 2 ≤ j → steerWeight P.cLam P.sStar (S.varpi P N1 k) j * S.sigma (j - 1) ≤
      (1 + εs) * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j)
    (hS13 : ∀ j : ℕ, 2 ≤ j → ∀ p : ℕ, p + 2 ≤ j →
      clockQuot S.sigma p j ≤ εs * steerWeight P.cLam P.sStar (S.varpi P N1 k) j)
    (hone : ∀ b : ℕ, 1 ≤ b → S.sigma 0 * (steerWeight P.cLam P.sStar (S.varpi P N1 k) 1 *
      rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1 ^ (b - 1)) ≤ 2 * gaugePi P N1 m ^ b) :
    ClockSums A P N1 k S m := by
  obtain ⟨hεs0, hεs2, hU, hCross, hQ2, hL4⟩ := hLO
  have h1ε : 0 < 1 - εs := by linarith
  set K₁ : ℝ := (1 - εs)⁻¹ with hK₁def
  have hK₁ : K₁ ≤ A.cUnit := by
    rw [hK₁def, inv_eq_one_div, div_le_iff₀ h1ε]; linarith
  have hKsum : ∀ p n : ℕ, ∑ j ∈ Finset.Ioc p n, clockQuot S.sigma p j ≤ K₁ := fun p n ↦ by
    rw [hK₁def, inv_eq_one_div, le_div_iff₀ h1ε, mul_comm]; exact hS1 p n
  have hL4' : (1 + εs) * K₁ + 2 ≤ A.cCross * A.cUnit := by
    have : (1 + εs) * K₁ = (3 - εs) / (1 - εs) - 2 := by grind
    rw [this, sub_add_cancel, div_le_iff₀ h1ε]
    linarith
  have hB1 : ∀ i, ClockSummable S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i 0 ∧
      clockSum S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i 0 ≤ K₁ :=
    fun i ↦ clockSum_zero_le hsig hX i (hKsum i)
  have hB7 : ∀ l, 1 ≤ l → l ≤ m + 1 → rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l ≤
      gaugePi P N1 m := by
    have hP0 : 0 ≤ gaugePi P N1 m := by
      have := hS8 (m + 1) (by omega) le_rfl
      rw [Nat.sub_self, pow_zero, one_mul] at this
      exact (hX (m + 1) (by omega)).trans this
    intro l hl hlm
    exact (hS8 l hl hlm).trans (mul_le_of_le_one_left hP0 (pow_le_one₀ hεs0 (by linarith)))
  have hB10 : ∀ i l, i + 2 ≤ l →
      clockQuot S.sigma i l ≤ εs * steerWeight P.cLam P.sStar (S.varpi P N1 k) l :=
    fun i l h ↦ hS13 l (by omega) i h
  have hb2 : ∀ l, 2 ≤ l → S.sigma (l - 1) * steerWeight P.cLam P.sStar (S.varpi P N1 k) l ≤
      (1 + εs) * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l := fun l hl ↦ by grind
  set X := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
  set lam := steerWeight P.cLam P.sStar (S.varpi P N1 k)
  set Pim := gaugePi P N1 m
  have hPim : 0 ≤ Pim := (hX 1 le_rfl).trans (hB7 1 le_rfl (by omega))
  have hc0 : 0 ≤ A.cCross := zero_le_one.trans hCross
  have hcQ1 : 1 ≤ A.cQ := by linarith
  have hcQ0 : 0 ≤ A.cQ := by linarith
  have hcQb : ∀ b, 1 ≤ b → 2 ≤ A.cQ ^ b := fun b hb ↦
    hQ2.trans (by simpa using pow_le_pow_right₀ hcQ1 hb)
  have core : ∀ b, 1 ≤ b → b ≤ Q P m → ∀ i, i ≤ m →
      ClockSummable S.sigma X i b ∧ clockSum S.sigma X i b ≤
        K₁ * Pim ^ b + εs * (A.cQ ^ b * Pim ^ b) :=
    fun b hb hbQ i him ↦ clockSum_le_of_crossSum_le hsig hX hlam hεs0 (hB1 i) hB7 (hB10 i)
      (ha b hb hbQ) him
  refine ⟨?_, ?_, ?_⟩
  · intro b hbQ i him
    rcases Nat.eq_zero_or_pos b with hb0 | hb
    · subst hb0
      refine ⟨(hB1 i).1, (hB1 i).2.trans ?_⟩
      unfold unitTwo
      rw [pow_zero, pow_zero, mul_one]
      linarith
    · obtain ⟨hs, hle⟩ := core b hb hbQ i him
      refine ⟨hs, hle.trans ?_⟩
      unfold unitTwo
      have hPb := pow_nonneg hPim b
      have hQPb : 0 ≤ A.cQ ^ b * Pim ^ b := mul_nonneg (pow_nonneg hcQ0 b) hPb
      have h1 : K₁ * Pim ^ b ≤ A.cUnit * Pim ^ b := mul_le_mul_of_nonneg_right hK₁ hPb
      have h2 : εs * (A.cQ ^ b * Pim ^ b) ≤ 1 * (A.cQ ^ b * Pim ^ b) :=
        mul_le_mul_of_nonneg_right (by linarith) hQPb
      linarith [h1, h2, show (A.cUnit + A.cQ ^ b) * Pim ^ b = A.cUnit * Pim ^ b +
          1 * (A.cQ ^ b * Pim ^ b) by ring]
  · intro b hb hbQ i hi1 him1
    obtain ⟨hs, hle⟩ := core b hb hbQ (i - 1) (by omega)
    have hPb := pow_nonneg hPim b
    set e : ℕ → ℝ := fun l ↦ if l = i then X i ^ b else 0 with hedef
    have hεs0' : ∀ l ∉ ({i} : Finset ℕ), e l = 0 := fun l hl ↦ by grind
    have he_sum : Summable e := summable_of_ne_finset_zero hεs0'
    have he_tsum : ∑' l, e l = X i ^ b := by
      simp only [hedef]; exact tsum_ite_eq i (fun _ ↦ X i ^ b)
    have hf0 : ∀ l, 0 ≤ minClockTerm A.cCross S.sigma X i b l := fun l ↦ by
      unfold minClockTerm clockQuot
      split_ifs
      · exact mul_nonneg (le_min zero_le_one (mul_nonneg hc0 (div_nonneg (hsig _).le (hsig _).le)))
          (pow_nonneg (hX l (by omega)) b)
      · exact le_rfl
    have hf_le : ∀ l, minClockTerm A.cCross S.sigma X i b l ≤
        e l + A.cCross * clockTerm S.sigma X (i - 1) b l := fun l ↦ by
      simp only [hedef]
      unfold minClockTerm clockTerm
      by_cases hli : l = i
      · subst hli
        rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_left (by omega)]
        have hA : min 1 (A.cCross * clockQuot S.sigma (l - 1) l) * X l ^ b ≤ X l ^ b :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (hX l (by omega)) b)).trans_eq
            (one_mul _)
        have hB : 0 ≤ A.cCross * (clockQuot S.sigma (l - 1) l * X l ^ b) :=
          mul_nonneg hc0 (mul_nonneg (div_nonneg (hsig _).le (hsig _).le)
            (pow_nonneg (hX l (by omega)) b))
        linarith
      · rw [ite_eq_right hli, zero_add]
        by_cases hil : i ≤ l
        · rw [ite_eq_left hil, ite_eq_left (by omega), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (hX l (by omega)) b)
        · rw [ite_eq_right hil, ite_eq_right (by omega), mul_zero]
    have hg_sum : Summable fun l ↦ e l + A.cCross * clockTerm S.sigma X (i - 1) b l :=
      he_sum.add (hs.mul_left _)
    have hf_sum : Summable (minClockTerm A.cCross S.sigma X i b) :=
      Summable.of_nonneg_of_le hf0 hf_le hg_sum
    refine ⟨hf_sum, ?_⟩
    have hXi : X i ^ b ≤ Pim ^ b := pow_le_pow_left₀ (hX i (by omega)) (hB7 i hi1 him1) b
    have hcc : 2 ≤ A.cCross * A.cQ ^ b := by
      have := mul_le_mul hCross (hcQb b hb) zero_le_two hc0
      linarith
    have k1 : 1 ≤ A.cCross * A.cQ ^ b * (1 - εs) := by nlinarith [hcc, hεs2]
    have k2 := mul_le_mul_of_nonneg_right k1 hPb
    have k3 := mul_le_mul_of_nonneg_right hK₁ (mul_nonneg hc0 hPb)
    calc ∑' l, minClockTerm A.cCross S.sigma X i b l
        ≤ ∑' l, (e l + A.cCross * clockTerm S.sigma X (i - 1) b l) :=
          hf_sum.tsum_le_tsum hf_le hg_sum
      _ = X i ^ b + A.cCross * clockSum S.sigma X (i - 1) b := by
          rw [he_sum.tsum_add (hs.mul_left _), he_tsum, tsum_mul_left]; rfl
      _ ≤ Pim ^ b + A.cCross * (K₁ * Pim ^ b + εs * (A.cQ ^ b * Pim ^ b)) :=
          add_le_add hXi (mul_le_mul_of_nonneg_left hle hc0)
      _ ≤ A.cCross * unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by
          unfold unitTwo
          nlinarith [k2, k3]
  · intro b hb hbQ i him
    obtain ⟨hs, hle⟩ := core b hb hbQ i him
    have hPb := pow_nonneg hPim b
    have hσ := hsig i
    set e : ℕ → ℝ := fun l ↦ if l = 1 then 2 * Pim ^ b else 0 with hedef
    have hεs0' : ∀ l ∉ ({1} : Finset ℕ), e l = 0 := fun l hl ↦ by grind
    have he_sum : Summable e := summable_of_ne_finset_zero hεs0'
    have he_tsum : ∑' l, e l = 2 * Pim ^ b := by
      simp only [hedef]; exact tsum_ite_eq 1 (fun _ ↦ 2 * Pim ^ b)
    have hpow : ∀ l, X l * X l ^ (b - 1) = X l ^ b := fun l ↦ by
      rw [← pow_succ', Nat.sub_add_cancel hb]
    have hf_le : ∀ l, S.sigma i * tailCrossTerm lam X i (b - 1) l ≤
        (1 + εs) * clockTerm S.sigma X i b l + e l := fun l ↦ by
      simp only [hedef]
      unfold tailCrossTerm clockTerm
      by_cases hil : i + 1 ≤ l
      · rw [ite_eq_left hil, ite_eq_left hil]
        by_cases hl1 : l = 1
        · subst hl1
          have hi0 : i = 0 := by omega
          subst hi0
          rw [ite_eq_left rfl]
          have h1 : S.sigma 0 * (lam 1 * X 1 ^ (b - 1)) ≤ 2 * Pim ^ b := hone b hb
          have h2 : 0 ≤ (1 + εs) * (clockQuot S.sigma 0 1 * X 1 ^ b) :=
            mul_nonneg (by linarith) (mul_nonneg (div_nonneg (hsig _).le (hsig _).le)
              (pow_nonneg (hX 1 le_rfl) b))
          linarith
        · rw [ite_eq_right hl1, add_zero]
          have hl2 : 2 ≤ l := by omega
          have hq : S.sigma i * lam l = clockQuot S.sigma i l * (S.sigma (l - 1) * lam l) := by
            unfold clockQuot; field_simp [(hsig (l - 1)).ne']
          calc S.sigma i * (lam l * X l ^ (b - 1)) =
                clockQuot S.sigma i l * (S.sigma (l - 1) * lam l) * X l ^ (b - 1) := by
                grind
            _ ≤ clockQuot S.sigma i l * ((1 + εs) * X l) * X l ^ (b - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb2 l hl2)
                  (div_nonneg (hsig _).le (hsig _).le)) (pow_nonneg (hX l (by omega)) _)
            _ = (1 + εs) * (clockQuot S.sigma i l * X l ^ b) := by rw [← hpow l]; ring
      · rw [ite_eq_right hil, ite_eq_right hil, mul_zero, mul_zero, zero_add]
        split_ifs
        · exact mul_nonneg zero_le_two hPb
        · exact le_rfl
    have hg_sum : Summable fun l ↦ (1 + εs) * clockTerm S.sigma X i b l + e l :=
      (hs.mul_left _).add he_sum
    have hf0 : ∀ l, 0 ≤ tailCrossTerm lam X i (b - 1) l := fun l ↦ by
      unfold tailCrossTerm; split_ifs
      · exact mul_nonneg (hlam l (by omega)) (pow_nonneg (hX l (by omega)) _)
      · exact le_rfl
    have hf_le' : ∀ l, tailCrossTerm lam X i (b - 1) l ≤
        (S.sigma i)⁻¹ * ((1 + εs) * clockTerm S.sigma X i b l + e l) := fun l ↦ by
      rw [← div_eq_inv_mul, le_div_iff₀ hσ, mul_comm]
      exact hf_le l
    have hf_sum : Summable (tailCrossTerm lam X i (b - 1)) :=
      Summable.of_nonneg_of_le hf0 hf_le' (hg_sum.mul_left _)
    refine ⟨hf_sum, ?_⟩
    have k1 : (1 + εs) * εs ≤ A.cCross := by nlinarith
    have k2 := mul_le_mul_of_nonneg_right k1 (mul_nonneg (pow_nonneg hcQ0 b) hPb)
    have k3 := mul_le_mul_of_nonneg_right hL4' hPb
    calc S.sigma i * ∑' l, tailCrossTerm lam X i (b - 1) l
        = ∑' l, S.sigma i * tailCrossTerm lam X i (b - 1) l := tsum_mul_left.symm
      _ ≤ ∑' l, ((1 + εs) * clockTerm S.sigma X i b l + e l) :=
          (hf_sum.mul_left _).tsum_le_tsum hf_le hg_sum
      _ = (1 + εs) * clockSum S.sigma X i b + 2 * Pim ^ b := by
          rw [(hs.mul_left _).tsum_add he_sum, he_tsum, tsum_mul_left]; rfl
      _ ≤ (1 + εs) * (K₁ * Pim ^ b + εs * (A.cQ ^ b * Pim ^ b)) + 2 * Pim ^ b :=
          add_le_add (mul_le_mul_of_nonneg_left hle (by linarith)) le_rfl
      _ ≤ A.cCross * unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by
          unfold unitTwo
          nlinarith [k2, k3]

/-- The letter `c_Λ` is at most the letter gauge. -/
private theorem cLam_le_letterGauge (W : StageWindows) (A : Letters) (P : DesignParams) :
    P.cLam ≤ letterGauge W A P := by
  have h1 : P.cLam ≤ P.cLam ^ 2 + 1 := by nlinarith [sq_nonneg (P.cLam - 1)]
  unfold letterGauge
  linarith [sq_nonneg W.CW, sq_nonneg W.Cvth, sq_nonneg W.Cphi, sq_nonneg W.zetaHi,
    sq_nonneg (W.zetaLo⁻¹), sq_nonneg W.COmHat, sq_nonneg W.rhoPlus, sq_nonneg W.CWall,
    sq_nonneg A.cUnit, sq_nonneg A.cQ, sq_nonneg A.cZetaDer, sq_nonneg A.cCross,
    sq_nonneg (P.cLam⁻¹), sq_nonneg P.zPlus, sq_nonneg P.psiPlus, sq_nonneg P.sStar,
      sq_nonneg P.Lambda1,
    sq_nonneg P.H2]

/-- The first stage term: `σ₀ ϖ₁ X₁^(b-1) ≤ 2 Π_m^b` for `b ≥ 1`. -/
private theorem stage_one_term_le {W : StageWindows} {A : Letters} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible)
    (hE : EpsSmall W A P ε)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs9 : SchedS9 P ε N1 k S.sigma (S.sTilt P N1 k) (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
      (S.varpi P N1 k) 1)
    {m : ℕ} (hm : 1 ≤ m) (hPi0 : 0 ≤ gaugePi P N1 m)
    (hs8 : rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1 ≤ ε ^ (m + 1 - 1) * gaugePi P N1 m)
    (b : ℕ) (hb : 1 ≤ b) :
    S.sigma 0 * (steerWeight P.cLam P.sStar (S.varpi P N1 k) 1 *
      rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1 ^ (b - 1)) ≤ 2 * gaugePi P N1 m ^ b := by
  have hG := hs9.Gam_one_ge le_rfl
  have hX := hs9.rateX_one_eq le_rfl
  set X1 := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1
  set Pim := gaugePi P N1 m
  have hs0 := hP.sStar_pos
  have hs1 := hP.sStar_lt_one
  have hc := hP.cLam_pos
  have hL := hP.Lambda1_pos
  have hσ : 0 ≤ P.sigma0 := Real.sqrt_nonneg _
  rw [hS.sigma_zero]
  have hlam : steerWeight P.cLam P.sStar (S.varpi P N1 k) 1 = P.cLam * P.Lambda1 * P.sStar := by rfl
  rw [hlam]
  have hG' : (5 / 6 * P.sStar) * P.sigma0 ≤ S.Gam P N1 k 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hσ) hG
    nlinarith [pow_le_of_le_one hs0.le hs1.le (by norm_num : (3 : ℕ) ≠ 0)]
  have hX0 : 0 ≤ X1 := by
    rw [hX]; exact mul_nonneg hL.le (le_trans (by positivity) hG')
  have hstep1 : P.sigma0 * (P.cLam * P.Lambda1 * P.sStar) ≤ 6 / 5 * P.cLam * X1 := by
    rw [hX]
    have := mul_le_mul_of_nonneg_left hG' (mul_nonneg hc.le hL.le)
    nlinarith
  have hεm : ε ^ (m + 1 - 1) ≤ ε := by
    rw [Nat.add_sub_cancel]
    calc ε ^ m ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 hm
      _ = ε := pow_one ε
  have hXε : X1 ≤ ε * Pim := hs8.trans (mul_le_mul_of_nonneg_right hεm hPi0)
  have hXP : X1 ≤ Pim := hXε.trans (by nlinarith)
  have hXpow : X1 ^ (b - 1) ≤ Pim ^ (b - 1) := pow_le_pow_left₀ hX0 hXP _
  have hcε : P.cLam * ε ≤ 1 := by
    have hg := cLam_le_letterGauge W A P
    have hg2 : (2 : ℝ) ≤ letterGauge W A P := by
      unfold letterGauge
      linarith [sq_nonneg P.cLam, sq_nonneg W.CW, sq_nonneg W.Cvth, sq_nonneg W.Cphi,
          sq_nonneg W.zetaHi,
        sq_nonneg (W.zetaLo⁻¹), sq_nonneg W.COmHat, sq_nonneg W.rhoPlus, sq_nonneg W.CWall,
        sq_nonneg A.cUnit, sq_nonneg A.cQ, sq_nonneg A.cZetaDer, sq_nonneg A.cCross,
        sq_nonneg (P.cLam⁻¹), sq_nonneg P.zPlus, sq_nonneg P.psiPlus, sq_nonneg P.sStar,
          sq_nonneg P.Lambda1,
        sq_nonneg P.H2]
    have hg8 : letterGauge W A P ≤ letterGauge W A P ^ 8 := by
      calc letterGauge W A P = letterGauge W A P ^ 1 := (pow_one _).symm
        _ ≤ letterGauge W A P ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc P.cLam * ε ≤ letterGauge W A P ^ 8 * ε :=
          mul_le_mul_of_nonneg_right (hg.trans hg8) hε.le
      _ = ε * letterGauge W A P ^ 8 := mul_comm _ _
      _ ≤ 1 := hE.2
  have hPb : 0 ≤ Pim ^ (b - 1) := pow_nonneg hPi0 _
  have hpow : Pim * Pim ^ (b - 1) = Pim ^ b := by rw [← pow_succ', Nat.sub_add_cancel hb]
  calc P.sigma0 * (P.cLam * P.Lambda1 * P.sStar * X1 ^ (b - 1))
      = (P.sigma0 * (P.cLam * P.Lambda1 * P.sStar)) * X1 ^ (b - 1) := by ring
    _ ≤ (6 / 5 * P.cLam * X1) * Pim ^ (b - 1) :=
        mul_le_mul hstep1 hXpow (pow_nonneg hX0 _) (by nlinarith)
    _ ≤ (6 / 5 * P.cLam * (ε * Pim)) * Pim ^ (b - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXε (by nlinarith)) hPb
    _ = 6 / 5 * (P.cLam * ε) * Pim ^ b := by rw [← hpow]; ring
    _ ≤ 6 / 5 * 1 * Pim ^ b := by
        have := pow_nonneg hPi0 b
        nlinarith
    _ ≤ 2 * Pim ^ b := by have := pow_nonneg hPi0 b; nlinarith

end ClockSumsStatement

namespace ClockSumsStatement

open Letters StageAnalysis StageAnalysis.ReadoutFacts

/-- Part (b) at stage `m` for a readout satisfying `StdHypS`, the letter order, `EpsSmall` and the
schedule facts. -/
private theorem clockSums_of_stdHypS (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (h : StdHypS W P B ε N1 k S)
    (hA : Order A W P ε) (hE : EpsSmall W A P ε) (hs1 : ∀ n : ℕ, SchedS1 ε S.sigma n)
    (hs8 : ∀ n : ℕ, SchedS8 W P ε N1 S.sigma (S.sTilt P N1 k) (S.Gam P N1 k)
      (SkeletonReadout.Lam P N1 k) n)
    (hs9 : ∀ n : ℕ, SchedS9 P ε N1 k S.sigma (S.sTilt P N1 k) (S.Gam P N1 k)
      (SkeletonReadout.Lam P N1 k)
      (S.varpi P N1 k) n)
    (hs10 : ∀ n : ℕ, sched_S10 ε S.sigma (S.sTilt P N1 k) (S.Gam P N1 k)
      (SkeletonReadout.Lam P N1 k) n)
    (hs11 : ∀ n : ℕ, sched_S11 P ε (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (S.varpi P N1 k) n)
    (hs13 : ∀ n : ℕ, sched_S13 P ε N1 k S.sigma (S.varpi P N1 k) n)
    (m : ℕ) (hm : 1 ≤ m) (ha : SteeringSumBound A P N1 k S m) : ClockSums A P N1 k S m := by
  have hS : ReadoutFacts W P ε N1 k S := h.facts
  have hε4 : ε ≤ 1 / 4 := (h.eps_le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := by linarith [hε4]
  have hPi0 : 0 ≤ gaugePi P N1 m := by
    have h1 := (hs8 (m + 1)).rateX_le_pow_gauge hm le_rfl (by omega : 1 ≤ m + 1) le_rfl
    rw [Nat.sub_self, pow_zero, one_mul] at h1
    exact ((hs10 (m + 1)).rateX_pos (by omega) le_rfl).le.trans h1
  refine clockSums_of_steeringSumBound A P ε N1 k S (clockLetterBounds_of_order hA h.eps_pos.le hε4)
      m ha hS.sigma_pos
    (fun l hl ↦ ((hs10 l).rateX_pos hl le_rfl).le) (fun l hl ↦ ?_)
    (fun p n ↦ (hs1 n).sum_clockQuot p le_rfl)
    (fun i hi him ↦ ?_) (fun j hj ↦ (hs9 j).steerWeight_sigma_le hj le_rfl)
    (fun j hj p hp ↦ (hs13 j).clockQuot_le_steerWeight hj le_rfl hp)
    (fun b hb ↦ stage_one_term_le hS h.admissible hE h.eps_pos hε1 (hs9 1) hm hPi0
      ((hs8 (m + 1)).rateX_le_pow_gauge hm le_rfl le_rfl (by omega)) b hb)
  · rcases Nat.lt_or_ge l 2 with hl2 | hl2
    · have : l = 1 := by omega
      subst this
      change 0 ≤ tiltAmplitude P 1 (logGain P N1 k 1) (S.sigma (1 - 2)) (S.sigma (1 - 1))
      unfold tiltAmplitude
      rw [ite_eq_left le_rfl]
      exact mul_nonneg (mul_nonneg h.admissible.cLam_pos.le h.admissible.Lambda1_pos.le)
        h.admissible.sStar_pos.le
    · exact ((hs11 l).steerWeight_pos hl2 le_rfl).le
  · exact (hs8 (m + 1)).rateX_le_pow_gauge hm le_rfl hi him

/-- Under the facts of Lemma S the clock law of the schedule holds at every stage. -/
theorem clockLaw_of_lemmaSFacts {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (n : ℕ) :
    SchedClockLaw W P N1 S.sigma n :=
  ⟨hS.sigma_zero, fun j hj _ ↦ ⟨hS.sigma_pos j, hS.clock_window hj⟩⟩

end ClockSumsStatement

open TimeRegularity.ClockSumsStatement StageAnalysis in
/-- Lemma 4.18 (b), from the sum part of (a); the schedule facts S1, S8, S9, S10, S11 and S13 hold
beyond their thresholds. -/
theorem ClockSumsStatement.proof (ha : SteeringSumBoundStatement) : ClockSumsStatement := by
  intro W A P B ε hW hAv hA hE hP hC hB
  obtain ⟨Na, hNa⟩ := ha W A P B ε hW hAv hA hE hP hC hB
  by_cases hε : 0 < ε ∧ ε ≤ 1 / 2
  · obtain ⟨N1s, hN1⟩ := SchedS1Closed.proof W P hP ε hε.1 hε.2
    obtain ⟨N8s, hN8⟩ := SchedS8Closed.proof W hW P hP ε hε.1 hε.2
    obtain ⟨N9s, hN9⟩ := SchedS9Closed.proof W hW P hP ε hε.1 hε.2
    obtain ⟨N10s, hN10⟩ := SchedS10Closed.proof W hW P hP ε hε.1 hε.2
    obtain ⟨N11s, hN11⟩ := SchedS11Closed.proof W hW P hP ε hε.1 hε.2
    obtain ⟨N13s, hN13⟩ := SchedS13Closed.proof W hW P hP ε hε.1 hε.2
    refine ⟨max Na (max N1s (max N8s (max N9s (max N10s (max N11s N13s))))), ?_⟩
    intro N1 hN k S hst m hm
    have hk : KAdmissible P k := hst.kAdmissible
    have hS : ReadoutFacts W P ε N1 k S := hst.facts
    have hNa' : Na ≤ N1 := le_trans (le_max_left _ _) hN
    have hle : max N1s (max N8s (max N9s (max N10s (max N11s N13s)))) ≤ N1 :=
      le_trans (le_max_right _ _) hN
    have h1 : N1s ≤ N1 := le_trans (le_max_left _ _) hle
    have h8 : N8s ≤ N1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
    have h9 : N9s ≤ N1 :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hle
    have h10 : N10s ≤ N1 :=
      le_trans
        (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_max_right _ _)) hle
    have h11 : N11s ≤ N1 :=
      le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hle
    have h13 : N13s ≤ N1 :=
      le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hle
    have hcl := clockLaw_of_lemmaSFacts hS
    exact clockSums_of_stdHypS W A P B ε N1 k S hst hA hE
      (fun n ↦ hN1 N1 h1 k hk S.sigma n (hcl _)) (fun n ↦ hN8 N1 h8 k hk S.sigma n (hcl _))
      (fun n ↦ hN9 N1 h9 k hk S.sigma n (hcl _)) (fun n ↦ hN10 N1 h10 k hk S.sigma n (hcl _))
      (fun n ↦ hN11 N1 h11 k hk S.sigma n (hcl _)) (fun n ↦ hN13 N1 h13 k hk S.sigma n (hcl _))
      m hm (hNa N1 hNa' k S hst m hm)
  · refine ⟨Na, fun N1 _ k S hst ↦ absurd ⟨hst.eps_pos, ?_⟩ hε⟩
    exact le_trans (le_trans (hst.eps_le.trans (min_le_left _ _)) (min_le_left _ _)) (by norm_num)

end AffineCore.TimeRegularity

end
