/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.Main
public import AffineCore.Gauge.Statement.TimeRegularity.Table
import AffineCore.Skeleton.Statement.StdHypS
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Gauge.Framework.Ladder.LinearSystem
import AffineCore.Gauge.Framework.Ladder.BoundedAllOrders
import AffineCore.Gauge.Proofs.TimeRegularity.ClockSums
import AffineCore.Gauge.Proofs.TimeRegularity.AngleGapSizes
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Theorem A, part A3: bounds of every order

Part A3 of Theorem A at a stage `m`: the stirring angle is smooth with each derivative bounded by
`C n` times the steering sum, `|ψ'| ≤ C_ψ`, and the strain, flow maps, covector, gradient,
coefficients, amplitudes and ramp of stage `m` are bounded at every order on `[t_in(m), T*)`
(`AllOrdersControl.proof`). The proof covers `[t_in(m), T*)` by the windows of the later stages
(`tiling_cover`), bounds each ladder sum of Proposition 4.11 by a convergent clock or
steering sum of Lemma 4.18, and builds the remaining quantities from the base inputs
`BaseInputs` by products and compositions.
-/

public section

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace AffineCore.TimeRegularity

open BoussinesqBlowup Ladders LadderAux AffineCore.StageAnalysis

namespace AllOrdersControl

/-- For `m ≤ l`: `t_in(m) ≤ t_in(l) < t_b(l) < T*`. -/
private theorem tiling_window (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (m l : ℕ) (hm : 1 ≤ m) (hml : m ≤ l) :
    S.tIn m ≤ S.tIn l ∧ S.tIn l < S.tB l ∧ S.tB l < S.Tstar := by
  have hmono := TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S hb m l hm hml
  obtain ⟨-, -, hstage, -⟩ := hb
  obtain ⟨h1, h2, h3, -, h5, -⟩ := hstage l (hm.trans hml)
  exact ⟨hmono, by linarith, h5⟩

/-- Every time of `[t_in(m), T*)` lies in the window of some stage `l ≥ m`. -/
private theorem tiling_cover (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) (t : ℝ)
    (ht : t ∈ Ico (S.tIn m) S.Tstar) : ∃ l : ℕ, m ≤ l ∧ t ∈ S.Wwin l := by
  classical
  have hlim : Tendsto S.tIn atTop (𝓝 S.Tstar) := hb.2.2.2.2.1
  have hev : ∀ᶠ l in atTop, t < S.tIn l := hlim.eventually (lt_mem_nhds ht.2)
  obtain ⟨L, hL⟩ := (hev.and (eventually_gt_atTop m)).exists
  let Q : ℕ → Prop := fun l ↦ m < l ∧ t < S.tIn l
  have hQ : ∃ l, Q l := ⟨L, hL.2, hL.1⟩
  set l₀ := Nat.find hQ
  obtain ⟨hml₀, htl₀⟩ : Q l₀ := Nat.find_spec hQ
  have hl₀pos : 1 ≤ l₀ := by omega
  refine ⟨l₀ - 1, by omega, ?_, ?_⟩
  · by_contra h
    push Not at h
    rcases Nat.lt_or_ge m (l₀ - 1) with hlt | hge
    · have hmin := Nat.find_min hQ (show l₀ - 1 < l₀ by omega)
      exact hmin ⟨hlt, h⟩
    · have : l₀ - 1 = m := by omega
      rw [this] at h
      exact absurd ht.1 (not_le.mpr h)
  · obtain ⟨-, -, hstage, -⟩ := hb
    obtain ⟨-, -, -, h4, -⟩ := hstage (l₀ - 1) (by omega)
    have : l₀ - 1 + 1 = l₀ := by omega
    rw [h4, this]
    exact htl₀.le

/-- A ladder sum whose terms are dominated by a nonnegative summable sequence is at most its sum. -/
private theorem bao_ladderSum_le_of_hasSum {X a F : ℕ → ℝ} {k : ℕ} {S : ℝ}
    (hterm : ∀ j, a j * X j ^ k ≤ F j) (hF0 : ∀ j, 0 ≤ F j) (hF : HasSum F S) (l : ℕ) :
    ladderSum X a l k ≤ S := by
  unfold ladderSum
  calc ∑ j ∈ Finset.range (l + 1), a j * X j ^ k ≤ ∑ j ∈ Finset.range (l + 1), F j :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ S := by
        rw [← hF.tsum_eq]
        exact hF.summable.sum_le_tsum (Finset.range (l + 1)) fun j _ ↦ hF0 j

/-- The clock quotients are positive. -/
private theorem bao_clockQuot_pos {sig : ℕ → ℝ} (hsig : ∀ j, 0 < sig j) (p j : ℕ) :
    0 < clockQuot sig p j :=
  div_pos (hsig p) (hsig (j - 1))

/-- The ladder sum with the E4 weights is bounded by `σ_p` times the clock sum. -/
private theorem bao_ladderSum_E4 {sig X : ℕ → ℝ} (hsig : ∀ j, 0 < sig j)
    (hX : ∀ j, 1 ≤ j → 0 ≤ X j)
    {p k : ℕ} (hsum : ClockSummable sig X p k) (l : ℕ) :
    ladderSum X (fun j ↦ if p + 1 ≤ j then sig p * clockQuot sig p j else 0) l k
      ≤ sig p * clockSum sig X p k := by
  refine bao_ladderSum_le_of_hasSum (F := fun j ↦ sig p * clockTerm sig X p k j)
    (fun j ↦ ?_) (fun j ↦ mul_nonneg (hsig p).le
      (TimeRegularity.ClockSumsStatement.clockTerm_nonneg hsig hX p k j))
    (hsum.hasSum.mul_left (sig p)) l
  unfold clockTerm
  by_cases h : p + 1 ≤ j
  · rw [ite_eq_left h, ite_eq_left h]
    exact le_of_eq (by ring)
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]

/-- The ladder sum with the E3 weights is bounded through the clock sum. -/
private theorem bao_ladderSum_E3 {sig X : ℕ → ℝ} (hsig : ∀ j, 0 < sig j)
    (hX : ∀ j, 1 ≤ j → 0 ≤ X j)
    {q k : ℕ} (hq : 1 ≤ q) {c : ℝ} (hc : 0 ≤ c) (hsum : ClockSummable sig X q k) (l : ℕ) :
    ladderSum X (fun j ↦ if q ≤ j then c * clockQuotPlus sig q j else 0) l k
      ≤ c * (X q ^ k + clockSum sig X q k) := by
  have hS : HasSum (fun j ↦ c * ((if j = q then X q ^ k else 0) + clockTerm sig X q k j))
      (c * (X q ^ k + clockSum sig X q k)) :=
    ((hasSum_ite_eq q (X q ^ k)).add hsum.hasSum).mul_left c
  have hF0 : ∀ j, 0 ≤ c * ((if j = q then X q ^ k else 0) + clockTerm sig X q k j) := by
    intro j
    refine mul_nonneg hc (add_nonneg ?_
        (TimeRegularity.ClockSumsStatement.clockTerm_nonneg hsig hX q k j))
    by_cases h : j = q
    · rw [ite_eq_left h]
      exact pow_nonneg (hX q hq) k
    · rw [ite_eq_right h]
  refine bao_ladderSum_le_of_hasSum (fun j ↦ ?_) hF0 hS l
  unfold clockQuotPlus clockTerm
  by_cases hqj : q ≤ j
  · rw [ite_eq_left hqj]
    by_cases hjq : j = q
    · subst hjq
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega)]
      ring_nf
      exact le_rfl
    · rw [ite_eq_right hjq, ite_eq_right hjq, ite_eq_left (by omega), zero_add]
      exact le_of_eq (by ring)
  · rw [ite_eq_right hqj, zero_mul]
    have h := hF0 j
    unfold clockTerm at h
    exact h

/-- The ladder sum with the E2 weights is bounded through the clock sum of order `k - 1`. -/
private theorem bao_ladderSum_E2zeta {sig X Gam : ℕ → ℝ} (hsig : ∀ j, 0 < sig j)
    (hX : ∀ j, 1 ≤ j → 0 < X j) {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hΓ : 0 ≤ Gam q)
    (hsum : ClockSummable sig X (q - 1) (k - 1)) (l : ℕ) :
    ladderSum X (fun j ↦ if q ≤ j then Gam q / X j * clockQuot sig (q - 1) j else 0) l k
      ≤ Gam q * clockSum sig X (q - 1) (k - 1) := by
  have hX0 : ∀ j, 1 ≤ j → 0 ≤ X j := fun j hj ↦ (hX j hj).le
  refine bao_ladderSum_le_of_hasSum (F := fun j ↦
      Gam q * clockTerm sig X (q - 1) (k - 1) j)
    (fun j ↦ ?_) (fun j ↦
      mul_nonneg hΓ (TimeRegularity.ClockSumsStatement.clockTerm_nonneg hsig hX0 (q - 1) (k - 1) j))
    (hsum.hasSum.mul_left (Gam q)) l
  unfold clockTerm
  by_cases hqj : q ≤ j
  · rw [ite_eq_left hqj, ite_eq_left (by omega)]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    have hXj : X j ≠ 0 := (hX j (by omega)).ne'
    field_simp
    exact le_of_eq (by ring)
  · rw [ite_eq_right hqj, ite_eq_right (by omega), zero_mul, mul_zero]

/-- The ladder sum with the E7θ weights is bounded through the clock sum. -/
private theorem bao_ladderSum_E7theta {sig X s : ℕ → ℝ} (hsig : ∀ j, 0 < sig j)
    (hX : ∀ j, 1 ≤ j → 0 ≤ X j) {kk p k : ℕ} (hkk : 1 ≤ kk) (c : ℝ)
    (hsum : ClockSummable sig X (kk - 1) k) (l : ℕ) :
    ladderSum X (fun j ↦ if max (p + 1) 2 ≤ j then c * sHat s sig kk j else 0) l k
      ≤ |c| * ((∑ j ∈ Finset.Icc 1 kk, |sHat s sig kk j| * X j ^ k)
          + |s kk| * clockSum sig X (kk - 1) k) := by
  have hc : 0 ≤ |c| := abs_nonneg c
  set G : ℕ → ℝ := fun j ↦ if 1 ≤ j ∧ j ≤ kk then |sHat s sig kk j| * X j ^ k else 0 with hG
  have hG0 : ∀ j, 0 ≤ G j := fun j ↦ by
    simp only [hG]
    by_cases h : 1 ≤ j ∧ j ≤ kk
    · rw [ite_eq_left h]
      exact mul_nonneg (abs_nonneg _) (pow_nonneg (hX j h.1) k)
    · rw [ite_eq_right h]
  have hGsum : HasSum G (∑ j ∈ Finset.Icc 1 kk, |sHat s sig kk j| * X j ^ k) := by
    have h1 : HasSum G (∑ j ∈ Finset.Icc 1 kk, G j) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by grind
    have h2 : ∑ j ∈ Finset.Icc 1 kk, G j = ∑ j ∈ Finset.Icc 1 kk, |sHat s sig kk j| * X j ^ k :=
      Finset.sum_congr rfl fun j hj ↦ by grind
    rw [← h2]
    exact h1
  have hS : HasSum (fun j ↦ |c| * (G j + |s kk| * clockTerm sig X (kk - 1) k j))
      (|c| * ((∑ j ∈ Finset.Icc 1 kk, |sHat s sig kk j| * X j ^ k)
        + |s kk| * clockSum sig X (kk - 1) k)) :=
    (hGsum.add (hsum.hasSum.mul_left |s kk|)).mul_left |c|
  have hT0 : ∀ j, 0 ≤ |s kk| * clockTerm sig X (kk - 1) k j :=
    fun j ↦ mul_nonneg (abs_nonneg _)
      (TimeRegularity.ClockSumsStatement.clockTerm_nonneg hsig hX (kk - 1) k j)
  refine bao_ladderSum_le_of_hasSum (fun j ↦ ?_)
    (fun j ↦ mul_nonneg hc (add_nonneg (hG0 j) (hT0 j))) hS l
  by_cases hcond : max (p + 1) 2 ≤ j
  · rw [ite_eq_left hcond]
    have hj1 : 1 ≤ j := le_trans (by omega) ((le_max_right _ _).trans hcond)
    have habs : c * sHat s sig kk j * X j ^ k ≤ |c| * (|sHat s sig kk j| * X j ^ k) := by
      have hXk : 0 ≤ X j ^ k := pow_nonneg (hX j hj1) k
      have h1 : c * sHat s sig kk j ≤ |c * sHat s sig kk j| := le_abs_self _
      rw [abs_mul] at h1
      calc c * sHat s sig kk j * X j ^ k ≤ |c| * |sHat s sig kk j| * X j ^ k :=
            mul_le_mul_of_nonneg_right h1 hXk
        _ = |c| * (|sHat s sig kk j| * X j ^ k) := by ring
    by_cases hjk : j ≤ kk
    · have h1 : |c| * (|sHat s sig kk j| * X j ^ k) = |c| * G j := by grind
      have h2 : |c| * G j ≤ |c| * (G j + |s kk| * clockTerm sig X (kk - 1) k j) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hT0 j)) hc
      exact (habs.trans_eq h1).trans h2
    · have hmin : min j kk = kk := min_eq_right (by omega)
      have hterm : clockTerm sig X (kk - 1) k j = clockQuot sig (kk - 1) j * X j ^ k := by
        unfold clockTerm
        rw [ite_eq_left (by omega)]
      have h1 : |c| * (|sHat s sig kk j| * X j ^ k) =
          |c| * (|s kk| * clockTerm sig X (kk - 1) k j) := by
        unfold sHat
        rw [hmin, hterm, abs_mul, abs_of_pos (bao_clockQuot_pos hsig (kk - 1) j)]
        ring
      have h2 : |c| * (|s kk| * clockTerm sig X (kk - 1) k j)
          ≤ |c| * (G j + |s kk| * clockTerm sig X (kk - 1) k j) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hG0 j)) hc
      exact (habs.trans_eq h1).trans h2
  · rw [ite_eq_right hcond, zero_mul]
    exact mul_nonneg hc (add_nonneg (hG0 j) (hT0 j))

/-- The master constants of Proposition 4.11 are nonnegative. -/
private theorem bao_masterConst_nonneg {W : StageWindows} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {Cm : ℕ → ℝ}
    (h411 : LadderBounds W P B ε N1 k S Cm) (n : ℕ) : 0 ≤ Cm n := by
  obtain ⟨h0, hmono⟩ := (h411 n).1
  have h := hmono 0 n (Nat.zero_le n) le_rfl
  rw [h0] at h
  exact zero_le_one.trans h

/-- The clock rates are positive. -/
theorem bao_rateX_pos {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (j : ℕ) (hj : 1 ≤ j) :
    0 < rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j := by
  obtain ⟨-, -, hstage, -⟩ := hS.b
  obtain ⟨-, -, -, -, -, hG, hL, -⟩ := hstage j hj
  exact mul_pos hL hG

/-- `|ζ_j|` is bounded at every order on `[t_in(m), T*)`. -/
private theorem bao_zetaNorm {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hε1 : ε < 1)
    (Cm : ℕ → ℝ) (h411 : LadderBounds W P B ε N1 k S Cm)
    (hcs : ∀ i n : ℕ, ClockSummable S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i n)
    (m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q) (hqm : q ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ ‖S.zeta q t‖) := by
  have hsub : Ico (S.tIn m) S.Tstar ⊆ S.Iwin q := fun t ht ↦
    ⟨(TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S
      hS.b q m (by omega) hqm).trans ht.1, ht.2⟩
  have hζ : ContDiffOn ℝ ∞ (S.zeta q) (Ico (S.tIn m) S.Tstar) :=
    ((hS.junctions.1 q (by omega)).2.2.1).mono hsub
  have hne : ∀ t ∈ Ico (S.tIn m) S.Tstar, S.zeta q t ≠ 0 := fun t ht ↦ by
    obtain ⟨-, -, -, -, hlo, -⟩ := (hS.c q (by omega)).2 t (hsub ht)
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hlo)
  have hsig : ∀ j, 0 < S.sigma j := hS.d.2.2.2.2.2
  have hX : ∀ j, 1 ≤ j → 0 < rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j :=
    bao_rateX_pos hS
  have hΓ : 0 ≤ S.Gam P N1 k q := by
    obtain ⟨-, -, hstage, -⟩ := hS.b
    exact (hstage q (by omega)).2.2.2.2.2.1.le
  refine bao_of_laddered_windows_pos (hζ.norm ℝ hne) S.tIn S.tB m
    (fun l hml ↦ tiling_window W P ε N1 k S hS.b m l hm hml)
    (fun t ht ↦ tiling_cover W P ε N1 k S hS.b m hm t ht) Cm W.zetaHi
    (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
    (fun _ j ↦ if q ≤ j then S.Gam P N1 k q / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j
      * clockQuot S.sigma (q - 1) j else 0)
    (fun k' ↦ S.Gam P N1 k q * clockSum S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (q - 1) (k' - 1))
    (fun n l hml ↦ (((h411 n).2.2 l (by omega)).2.2.1 q hq (hqm.trans hml)).1)
    (fun k' l hk' _ ↦ bao_ladderSum_E2zeta hsig hX (by omega) hk' hΓ
      (hcs (q - 1) (k' - 1)) l)
    (bao_masterConst_nonneg h411)

/-- `|ζ_m|⁻¹` is bounded at every order there. -/
private theorem bao_zetaNormInv {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hε1 : ε < 1)
    (Cm : ℕ → ℝ) (h411 : LadderBounds W P B ε N1 k S Cm)
    (hcs : ∀ i n : ℕ, ClockSummable S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i n)
    (m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q) (hqm : q ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ ‖S.zeta q t‖⁻¹) := by
  have hsub : Ico (S.tIn m) S.Tstar ⊆ S.Iwin q := fun t ht ↦
    ⟨(TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S
      hS.b q m (by omega) hqm).trans ht.1, ht.2⟩
  have hζ : ContDiffOn ℝ ∞ (S.zeta q) (Ico (S.tIn m) S.Tstar) :=
    ((hS.junctions.1 q (by omega)).2.2.1).mono hsub
  have hpos : ∀ t ∈ Ico (S.tIn m) S.Tstar, 0 < ‖S.zeta q t‖ := fun t ht ↦ by
    obtain ⟨-, -, -, -, hlo, -⟩ := (hS.c q (by omega)).2 t (hsub ht)
    exact lt_of_lt_of_le (by linarith) hlo
  have hne : ∀ t ∈ Ico (S.tIn m) S.Tstar, S.zeta q t ≠ 0 := fun t ht ↦
    norm_pos_iff.mp (hpos t ht)
  have hsig : ∀ j, 0 < S.sigma j := hS.d.2.2.2.2.2
  have hX : ∀ j, 1 ≤ j → 0 < rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j :=
    bao_rateX_pos hS
  have hΓ : 0 ≤ S.Gam P N1 k q := by
    obtain ⟨-, -, hstage, -⟩ := hS.b
    exact (hstage q (by omega)).2.2.2.2.2.1.le
  refine bao_of_laddered_windows_pos ((hζ.norm ℝ hne).inv fun t ht ↦ (hpos t ht).ne') S.tIn S.tB m
    (fun l hml ↦ tiling_window W P ε N1 k S hS.b m l hm hml)
    (fun t ht ↦ tiling_cover W P ε N1 k S hS.b m hm t ht) Cm W.zetaLo⁻¹
    (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
    (fun _ j ↦ if q ≤ j then S.Gam P N1 k q / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j
      * clockQuot S.sigma (q - 1) j else 0)
    (fun k' ↦ S.Gam P N1 k q * clockSum S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (q - 1) (k' - 1))
    (fun n l hml ↦ (((h411 n).2.2 l (by omega)).2.2.1 q hq (hqm.trans hml)).2)
    (fun k' l hk' _ ↦ bao_ladderSum_E2zeta hsig hX (by omega) hk' hΓ
      (hcs (q - 1) (k' - 1)) l)
    (bao_masterConst_nonneg h411)

/-- `|ζ₁|` and its inverse are bounded at every order, being constant. -/
private theorem bao_zetaNorm_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ ‖S.zeta 1 t‖) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ ‖S.zeta 1 t‖⁻¹) := by
  have hsub : Ico (S.tIn m) S.Tstar ⊆ S.Iwin 1 := fun t ht ↦
    ⟨(TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k
      S hS.b 1 m le_rfl hm).trans ht.1, ht.2⟩
  have hone : ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.zeta 1 t‖ = 1 := fun t ht ↦ by
    obtain ⟨-, -, -, -, -, -, h1, -⟩ := (hS.c 1 le_rfl).2 t (hsub ht)
    exact h1 rfl
  exact ⟨bao_congr hone (bao_const 1 _ _),
    bao_congr (fun t ht ↦ by rw [hone t ht, inv_one]) (bao_const 1 _ _)⟩

/-- The base angles `θ_{0,j}` are bounded at every order. -/
private theorem bao_thetaPair0 {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S)
    (Cm : ℕ → ℝ) (h411 : LadderBounds W P B ε N1 k S Cm)
    (hcs : ∀ i n : ℕ, ClockSummable S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i n)
    (m kk : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ kk) (hkm : kk ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.thetaPair 0 kk) := by
  have hsub : Ico (S.tIn m) S.Tstar ⊆ S.Iwin kk := fun t ht ↦
    ⟨(TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S hS.b kk m hk hkm).trans ht.1, ht.2⟩
  have h0m : (0 : ℝ) ≤ S.tIn m := by
    have h1 : S.tIn 1 = 1 := hS.b.2.1
    have h2 := TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S hS.b 1 m le_rfl hm
    linarith
  have hsub0 : Ico (S.tIn m) S.Tstar ⊆ Ico 0 S.Tstar := fun t ht ↦ ⟨h0m.trans ht.1, ht.2⟩
  have hrepr : ∀ t, S.thetaPair 0 kk t = S.phi kk t + S.psi t := fun t ↦ by
    have hk0 : kk ≠ 0 := by omega
    simp [SkeletonReadout.thetaPair, SkeletonReadout.tilt, hk0]
  have hf : ContDiffOn ℝ ∞ (S.thetaPair 0 kk) (Ico (S.tIn m) S.Tstar) :=
    ((((hS.junctions.1 kk hk).2.2.2.1).mono hsub).add (hS.a.1.mono hsub0)).congr
      fun t _ ↦ hrepr t
  have hsig : ∀ j, 0 < S.sigma j := hS.d.2.2.2.2.2
  have hX0 : ∀ j, 1 ≤ j → 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j :=
    fun j hj ↦ (bao_rateX_pos hS j hj).le
  refine bao_of_laddered_windows_pos hf S.tIn S.tB m
    (fun l hml ↦ tiling_window W P ε N1 k S hS.b m l hm hml)
    (fun t ht ↦ tiling_cover W P ε N1 k S hS.b m hm t ht) Cm
    (if (0 : ℕ) = 0 then (1 + ε) * P.sStar else (1 + ε) * W.Cvth * S.sTilt P N1 k (0 + 1))
    (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
    (fun _ j ↦ if max (0 + 1) 2 ≤ j then cSharpTheta W * sHat (S.sTilt P N1 k) S.sigma kk j else 0)
    (fun k' ↦ |cSharpTheta W| * ((∑ j ∈ Finset.Icc 1 kk,
        |sHat (S.sTilt P N1 k) S.sigma kk j| * rateX (S.Gam P N1 k)
            (SkeletonReadout.Lam P N1 k) j ^ k')
      + |S.sTilt P N1 k kk| * clockSum S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
        (kk - 1) k'))
    (fun n l hml ↦ ((h411 n).2.2 l (by omega)).2.2.2.2.2.2.2.1 0 kk hk (hkm.trans hml))
    (fun k' l _ _ ↦ bao_ladderSum_E7theta hsig hX0 hk (cSharpTheta W) (hcs (kk - 1) k') l)
    (bao_masterConst_nonneg h411)

section Psi

open AffineCore.StageAnalysis

/-- The steering sums are nonnegative. -/
private theorem psi_crossSum_nonneg {lamStar X : ℕ → ℝ} (hlam : ∀ j, 1 ≤ j → 0 ≤ lamStar j)
    (hX : ∀ j, 1 ≤ j → 0 ≤ X j) (n : ℕ) : 0 ≤ crossSum lamStar X n :=
  tsum_nonneg (TimeRegularity.ClockSumsStatement.crossTerm_nonneg hlam hX n)

/-- A ladder sum with the steering weights is a partial sum of the cross terms. -/
private theorem psi_ladderSum_eq (lamStar X : ℕ → ℝ) (l n : ℕ) :
    ladderSum X (fun j ↦ if 1 ≤ j then lamStar j else 0) l n
      = ∑ j ∈ Finset.range (l + 1), crossTerm lamStar X n j := by
  unfold ladderSum crossTerm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : 1 ≤ j
  · simp only [h, ite_true]
  · simp only [h, ite_false, zero_mul]

/-- That ladder sum is at most the steering sum. -/
private theorem psi_ladderSum_le_crossSum {lamStar X : ℕ → ℝ} (hlam : ∀ j, 1 ≤ j → 0 ≤ lamStar j)
    (hX : ∀ j, 1 ≤ j → 0 ≤ X j) {n : ℕ} (hsum : CrossSummable lamStar X n) (l : ℕ) :
    ladderSum X (fun j ↦ if 1 ≤ j then lamStar j else 0) l n ≤ crossSum lamStar X n := by
  rw [psi_ladderSum_eq]
  exact hsum.sum_le_tsum _
      (fun j _ ↦ TimeRegularity.ClockSumsStatement.crossTerm_nonneg hlam hX n j)

/-- The stirring angle is smooth with derivatives at most `C n` times the steering sums. -/
theorem base_psi {W : StageWindows} {A : Letters} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (Cm : ℕ → ℝ)
    (h411 : LadderBounds W P B ε N1 k S Cm) (h18d : CrossStageSummable A P N1 k S)
    (hlam : ∀ j, 1 ≤ j → 0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j) :
    ContDiffOn ℝ ∞ S.psi (Ico 0 S.Tstar) ∧
      ∀ n : ℕ, 1 ≤ n →
        CrossSummable (steerWeight P.cLam P.sStar (S.varpi P N1 k))
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) n ∧
          ∀ t ∈ Ico 0 S.Tstar,
            ‖iteratedDerivWithin n S.psi (Ico 0 S.Tstar) t‖ ≤
              Cm n * crossSum (steerWeight P.cLam P.sStar (S.varpi P N1 k))
                (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) n := by
  have hX : ∀ j, 1 ≤ j → 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j :=
    fun j hj ↦ (bao_rateX_pos hS j hj).le
  obtain ⟨hsmooth, -, h1le, hzero⟩ := hS.a
  refine ⟨hsmooth, fun n hn ↦ ⟨(h18d n hn 0).1, fun t ht ↦ ?_⟩⟩
  have hcs := (h18d n hn 0).1
  have hCm : 0 ≤ Cm n := by
    obtain ⟨h0, hmono⟩ := (h411 n).1
    have := hmono 0 n (Nat.zero_le n) le_rfl
    linarith
  obtain ⟨-, h1, hstages, -⟩ := hS.b
  have h1T : (1 : ℝ) < S.Tstar := by grind
  by_cases ht1 : t < 1
  · have hb0 : 0 < (t + 1) / 2 := by linarith [ht.1]
    have hbT : (t + 1) / 2 < S.Tstar := by linarith
    have htb : t ∈ Icc 0 ((t + 1) / 2) := ⟨ht.1, by linarith⟩
    rw [← bao_iteratedDerivWithin_Icc_eq hsmooth hb0 le_rfl hbT n htb]
    have hz : Set.EqOn S.psi (fun _ ↦ (0 : ℝ)) (Icc 0 ((t + 1) / 2)) :=
      fun s hs ↦ hzero s ⟨hs.1, hs.2.trans (by linarith)⟩
    rw [iteratedDerivWithin_congr hz htb, iteratedDerivWithin_const_eq_zero _ _ hn, norm_zero]
    exact mul_nonneg hCm (psi_crossSum_nonneg hlam hX n)
  · have ht' : t ∈ Ico (S.tIn 1) S.Tstar := ⟨by rw [h1]; exact le_of_not_gt ht1, ht.2⟩
    obtain ⟨l, hl, htl⟩ := tiling_cover W P ε N1 k S hS.b 1 le_rfl t ht'
    obtain ⟨h0l, hlt, hbT⟩ := tiling_window W P ε N1 k S hS.b 1 l le_rfl hl
    have hrow := ((h411 n).2.2 l hl).2.2.2.2.2.2.2.2.2.2
    have hlad := hrow.2.2 n hn le_rfl t htl
    rw [bao_iteratedDerivWithin_Icc_eq hsmooth hlt (by rw [h1] at h0l; linarith) hbT n htl]
      at hlad
    exact hlad.trans (mul_le_mul_of_nonneg_left
        (psi_ladderSum_le_crossSum hlam hX hcs l) hCm)

/-- `|ψ'| ≤ C_ψ`. -/
private theorem base_psidot {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) :
    ∀ t ∈ Ico 0 S.Tstar, ‖S.psidot t‖ ≤ P.Cpsi := fun t ht ↦ by
  rw [Real.norm_eq_abs]
  exact hS.e.2.2.2.2.2.2.2.2.2.1 t ht

/-- The stirring angle is bounded at every order on `[0, T*)`. -/
theorem bao_psi_zero {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (Cm : ℕ → ℝ)
    (h411 : LadderBounds W P B ε N1 k S Cm) (h18d : CrossStageSummable A P N1 k S)
    (hlam : ∀ j, 1 ≤ j → 0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j) :
    IsBoundedAllOrders 0 S.Tstar S.psi := by
  obtain ⟨hsmooth, hbd⟩ := base_psi hS Cm h411 h18d hlam
  refine ⟨hsmooth, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · refine ⟨P.psiPlus, fun t ht ↦ ?_⟩
    rw [h0, iteratedDerivWithin_zero, Real.norm_eq_abs]
    exact hS.e.2.2.2.2.1 t ht
  · exact ⟨_, (hbd n hpos).2⟩

/-- The stirring angle is bounded at every order on `[t_in(m), T*)`. -/
theorem bao_psi {W : StageWindows} {A : Letters} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (Cm : ℕ → ℝ)
    (h411 : LadderBounds W P B ε N1 k S Cm) (h18d : CrossStageSummable A P N1 k S)
    (hlam : ∀ j, 1 ≤ j → 0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j)
    (m : ℕ) (hm : 1 ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar S.psi := by
  refine bao_mono (bao_psi_zero hS Cm h411 h18d hlam) ?_
  have h := TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S hS.b 1 m le_rfl hm
  rw [hS.b.2.1] at h
  exact zero_le_one.trans h

/-- `ψ'` is bounded at every order on `[0, T*)`. -/
theorem bao_psidot_zero {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (Cm : ℕ → ℝ)
    (h411 : LadderBounds W P B ε N1 k S Cm) (h18d : CrossStageSummable A P N1 k S)
    (hlam : ∀ j, 1 ≤ j → 0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j) :
    IsBoundedAllOrders 0 S.Tstar S.psidot := by
  obtain ⟨-, hbd⟩ := base_psi hS Cm h411 h18d hlam
  have hderiv := hS.a.2.1
  have heq : Set.EqOn S.psidot (derivWithin S.psi (Ico 0 S.Tstar)) (Ico 0 S.Tstar) :=
    fun t ht ↦ ((hderiv t ht).derivWithin (uniqueDiffOn_Ico 0 S.Tstar t ht)).symm
  refine ⟨hS.junctions.2.1, fun n ↦ ?_⟩
  obtain ⟨-, hb⟩ := hbd (n + 1) (Nat.succ_pos n)
  refine ⟨Cm (n + 1) * crossSum (steerWeight P.cLam P.sStar (S.varpi P N1 k))
    (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) (n + 1), fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr heq ht, ← iteratedDerivWithin_succ']
  exact hb t ht

/-- `ψ'` is bounded at every order on `[t_in(m), T*)`. -/
theorem bao_psidot {W : StageWindows} {A : Letters} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (Cm : ℕ → ℝ)
    (h411 : LadderBounds W P B ε N1 k S Cm) (h18d : CrossStageSummable A P N1 k S)
    (hlam : ∀ j, 1 ≤ j → 0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j)
    (m : ℕ) (hm : 1 ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar S.psidot := by
  refine bao_mono (bao_psidot_zero hS Cm h411 h18d hlam) ?_
  have h := TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S hS.b 1 m le_rfl hm
  rw [hS.b.2.1] at h
  exact zero_le_one.trans h

end Psi

section Frame

open AffineCore.StageAnalysis

/-- A two-sided inverse is `Ring.inverse`. -/
private theorem frame_inverse_eq (A B : Mat2) (h1 : A.comp B = ContinuousLinearMap.id ℝ R2)
    (h2 : B.comp A = ContinuousLinearMap.id ℝ R2) : Ring.inverse A = B := by
  let u : Units Mat2 := ⟨A, B, h1, h2⟩
  have h : Ring.inverse (u : Mat2) = ((u⁻¹ : Units Mat2) : Mat2) := Ring.inverse_unit u
  exact h

/-- If `M' = D M` then `(M⁻¹)' = -M⁻¹ D`. -/
private theorem frame_hasDerivWithinAt_inverse (M : ℝ → Mat2) (D B : Mat2) (s : Set ℝ) (t : ℝ)
    (hM : HasDerivWithinAt M (D.comp (M t)) s t) (h1 : (M t).comp B = ContinuousLinearMap.id ℝ R2)
    (h2 : B.comp (M t) = ContinuousLinearMap.id ℝ R2) :
    HasDerivWithinAt (fun τ ↦ Ring.inverse (M τ)) (-(B.comp D)) s t := by
  let u : Units Mat2 := ⟨M t, B, h1, h2⟩
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivWithinAt t hM
  refine h.congr_deriv ?_
  rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  change -(B * (D * M t) * B) = -(B * D)
  rw [mul_assoc, mul_assoc, (show M t * B = 1 from h1), mul_one]

/-- If the strain below is bounded at every order, so are the flow map and its inverse. -/
private theorem bao_frame {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m)
    (hD : IsBoundedAllOrders (S.tIn m) S.Tstar (S.Dbelow P N1 k m)) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.M m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.Minv m) := by
  have hlaw : ∀ t ∈ Ico (S.tIn m) S.Tstar,
      HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t)) (Ico (S.tIn m) S.Tstar) t :=
    fun t ht ↦ ((hS.loop.1 m hm).2.1 t ht).1
  have hinv : ∀ t ∈ Ico (S.tIn m) S.Tstar,
      (S.M m t).comp (S.Minv m t) = ContinuousLinearMap.id ℝ R2 ∧
        (S.Minv m t).comp (S.M m t) = ContinuousLinearMap.id ℝ R2 :=
    fun t ht ↦ ⟨(hS.f.1 m hm t ht).1, (hS.f.1 m hm t ht).2.1⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.M m t‖ ≤ K ∧ ‖S.Minv m t‖ ≤ K := by
    obtain ⟨-, hone, hgen⟩ := hS.f
    rcases Nat.lt_or_ge m 2 with h | h
    · have hm1 : m = 1 := by omega
      subst hm1
      exact ⟨1, fun t ht ↦ ⟨(hone t ht).1.le, (hone t ht).2.le⟩⟩
    · exact ⟨W.CK / S.sTilt P N1 k m, fun t ht ↦
        ⟨((hgen m h).2.2 t ht).1, ((hgen m h).2.2 t ht).2.1⟩⟩
  constructor
  · have hB := bao_clm_comp (E := Mat2) (F' := Mat2 →L[ℝ] Mat2)
      (ContinuousLinearMap.compL ℝ R2 R2 R2) hD
    refine bao_of_linearODE hB (fun t ht ↦ ?_) (fun t ht ↦ (hK t ht).1)
    rw [ContinuousLinearMap.compL_apply]
    exact hlaw t ht
  · have hB := bao_neg (bao_clm_comp (E := Mat2) (F' := Mat2 →L[ℝ] Mat2)
      (ContinuousLinearMap.compL ℝ R2 R2 R2).flip hD)
    refine bao_of_linearODE hB (fun t ht ↦ ?_) (fun t ht ↦ (hK t ht).2)
    have h := frame_hasDerivWithinAt_inverse (S.M m) (S.Dbelow P N1 k m t) (S.Minv m t)
      (Ico (S.tIn m) S.Tstar) t (hlaw t ht) (hinv t ht).1 (hinv t ht).2
    have h' : HasDerivWithinAt (S.Minv m) (-((S.Minv m t).comp (S.Dbelow P N1 k m t)))
        (Ico (S.tIn m) S.Tstar) t :=
      h.congr_of_mem (fun τ hτ ↦
        (frame_inverse_eq _ _ (hinv τ hτ).1 (hinv τ hτ).2).symm) ht
    have heq : (-((ContinuousLinearMap.compL ℝ R2 R2 R2).flip (S.Dbelow P N1 k m t))) (S.Minv m t)
        = -((S.Minv m t).comp (S.Dbelow P N1 k m t)) := by rfl
    rw [heq]
    exact h'

end Frame

section Rows
open AffineCore.StageAnalysis

/-- The vorticities of the landed layers are bounded at every order, from row E4. -/
private theorem base_Omega_lt {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {Cm : ℕ → ℝ}
    (h411 : LadderBounds W P B ε N1 k S Cm) {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hpm : p + 1 ≤ m) (L : ℕ → ℝ)
    (hL : ∀ kk l : ℕ, m ≤ l → ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (fun j ↦ if p + 1 ≤ j then S.sigma p * clockQuot S.sigma p j else 0) l kk ≤ L kk) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.Omega p) := by
  have hsm : ContDiffOn ℝ ∞ (S.Omega p) (Ico (S.tIn m) S.Tstar) :=
    (hS.junctions.1 p hp).2.2.2.2.2.mono
      (fun t ht ↦
        ⟨(TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S
          hS.b p m hp (by omega)).trans ht.1, ht.2⟩)
  refine bao_of_laddered_windows hsm S.tIn S.tB m
    (fun l hl ↦ tiling_window W P ε N1 k S hS.b m l hm hl)
    (fun t ht ↦ tiling_cover W P ε N1 k S hS.b m hm t ht) Cm (W.CW * S.sigma p)
    (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
    (fun _ ↦ fun j ↦ if p + 1 ≤ j then S.sigma p * clockQuot S.sigma p j else 0) L
    (fun n l hl ↦ ?_) hL (bao_masterConst_nonneg h411)
  obtain ⟨-, -, hrows⟩ := h411 n
  obtain ⟨-, -, -, -, hE4, -⟩ := hrows l (hm.trans hl)
  exact hE4 p hp (hpm.trans hl)

/-- The amplitudes of the landed layers are bounded at every order, from row E3. -/
private theorem base_Pamp_lt {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {Cm : ℕ → ℝ}
    (h411 : LadderBounds W P B ε N1 k S Cm) {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hqm : q + 1 ≤ m) (L : ℕ → ℝ)
    (hL : ∀ kk l : ℕ, m ≤ l → ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (fun j ↦ if q ≤ j then (1 + 2 * ε) * S.Pamp q (S.tB q) * (S.sigma (q - 1) / S.sigma q) *
        clockQuotPlus S.sigma q j else 0) l kk ≤ L kk) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.Pamp q) := by
  have hsm : ContDiffOn ℝ ∞ (S.Pamp q) (Ico (S.tIn m) S.Tstar) :=
    ((hS.junctions.1 q hq).2.2.2.2.1.mono
      (fun t ht ↦
        ⟨(TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S hS.b q m hq (by omega)).trans
          (And.left ht), And.right ht⟩)).neg
  refine bao_of_laddered_windows hsm S.tIn S.tB m
    (fun l hl ↦ tiling_window W P ε N1 k S hS.b m l hm hl)
    (fun t ht ↦ tiling_cover W P ε N1 k S hS.b m hm t ht) Cm
      ((1 + 2 * ε) * S.Pamp q (S.tB q))
    (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
    (fun _ ↦ fun j ↦ if q ≤ j then (1 + 2 * ε) * S.Pamp q (S.tB q) * (S.sigma (q - 1) / S.sigma q) *
        clockQuotPlus S.sigma q j else 0) L
    (fun n l hl ↦ ?_) hL (bao_masterConst_nonneg h411)
  obtain ⟨-, -, hrows⟩ := h411 n
  obtain ⟨-, -, -, hE3, -⟩ := hrows l (hm.trans hl)
  exact hE3 q hq (hqm.trans hl)

/-- Row E6 gives bounds for any linear functional of the top pair. -/
private theorem base_E6_clm {W : StageWindows} {Cm : ℕ → ℝ} {n m : ℕ} {a b : ℝ} (hab : a < b)
    {X : ℕ → ℝ} {Pf : ℕ → ℝ → ℝ} {Y : ℕ → ℝ → R2}
    (hE6 : RowE6 W Cm n m a b X Pf Y) (L : R2 →L[ℝ] ℝ) :
    ∃ Bd : ℝ, ∀ t ∈ Icc a b, ‖iteratedDerivWithin n (fun t ↦ L (Y m t)) (Icc a b) t‖ ≤ Bd := by
  obtain ⟨hsm, -, hP⟩ := hE6
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
      hsm.continuousOn
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨‖L‖ * K, fun t ht ↦ ?_⟩
    rw [hn, iteratedDerivWithin_zero]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK t ht) (norm_nonneg _))
  · obtain ⟨Pc, -, hPc⟩ := hP n hn le_rfl
    refine ⟨‖L‖ * (Cm n * X m ^ n * K), fun t ht ↦ ?_⟩
    obtain ⟨hPn, hPeq⟩ := hPc t ht
    have hft : ContDiffWithinAt ℝ (n : ℕ) (Y m) (Icc a b) t :=
      (hsm t ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_left L hft (uniqueDiffOn_Icc hab)
      ht (i := n) le_rfl
    have h1 : ‖iteratedDerivWithin n (fun t ↦ L (Y m t)) (Icc a b) t‖
        = ‖iteratedFDerivWithin ℝ n (L ∘ Y m) (Icc a b) t‖ := by
      rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      rfl
    rw [h1, hcomp]
    calc ‖L.compContinuousMultilinearMap (iteratedFDerivWithin ℝ n (Y m) (Icc a b) t)‖
        ≤ ‖L‖ * ‖iteratedFDerivWithin ℝ n (Y m) (Icc a b) t‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ = ‖L‖ * ‖iteratedDerivWithin n (Y m) (Icc a b) t‖ := by
          rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      _ ≤ ‖L‖ * (Cm n * X m ^ n * K) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [hPeq]
          calc ‖Pc t (Y m t)‖ ≤ ‖Pc t‖ * ‖Y m t‖ := (Pc t).le_opNorm _
            _ ≤ Cm n * X m ^ n * K := by
                apply mul_le_mul hPn (hK t ht) (norm_nonneg _)
                exact (norm_nonneg _).trans hPn

/-- `Θ_m` is the first coordinate of the top pair. -/
private theorem Theta_eq_Ytop (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (m : ℕ) :
    S.Theta m = fun t ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) (S.Ytop P N1 m t) := by
  funext t
  simp [SkeletonReadout.Ytop, e]

end Rows

section RowsSelf
open AffineCore.StageAnalysis

/-- `Θ_m` is bounded at every order, from row E6. -/
private theorem base_Theta_self {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {Cm : ℕ → ℝ}
    (h411 : LadderBounds W P B ε N1 k S Cm) {m : ℕ} (hm : 1 ≤ m) (L : ℕ → ℝ)
    (hL : ∀ kk l : ℕ, m + 1 ≤ l → ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (fun j ↦ if m ≤ j then (1 + 2 * ε) * S.Pamp m (S.tB m) * (S.sigma (m - 1) / S.sigma m) *
        clockQuotPlus S.sigma m j else 0) l kk ≤ L kk) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.Theta m) := by
  have hsm : ContDiffOn ℝ ∞ (S.Theta m) (Ico (S.tIn m) S.Tstar) := (hS.junctions.1 m hm).2.2.2.2.1
  have hTP : S.Theta m = fun t ↦ -S.Pamp m t := by
    funext t
    simp [SkeletonReadout.Pamp]
  refine bao_of_cover hsm (ι := {l : ℕ // m ≤ l}) (fun i ↦ S.tIn i.val) (fun i ↦ S.tB i.val)
    (fun i ↦ tiling_window W P ε N1 k S hS.b m i.val hm i.property) (fun t ht ↦ ?_) (fun n ↦ ?_)
  · obtain ⟨l, hl, ht'⟩ := tiling_cover W P ε N1 k S hS.b m hm t ht
    exact ⟨⟨l, hl⟩, ht'⟩
  · obtain ⟨-, -, hrows⟩ := h411 n
    obtain ⟨-, -, -, -, -, -, hE6, -⟩ := hrows m hm
    obtain ⟨_, hwin2, -⟩ := tiling_window W P ε N1 k S hS.b m m hm le_rfl
    obtain ⟨B6, hB6⟩ := base_E6_clm hwin2 hE6 (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)
    refine ⟨max B6 (max ((1 + 2 * ε) * S.Pamp m (S.tB m)) (Cm n * L n)), fun i t ht ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le i.property with hi | hi
    · have hi' : i.val = m := hi.symm
      rw [hi', Theta_eq_Ytop S P N1 m]
      exact (hB6 t (hi' ▸ ht)).trans (le_max_left _ _)
    · obtain ⟨-, -, hrows'⟩ := h411 n
      obtain ⟨-, -, -, hE3, -⟩ := hrows' i.val (hm.trans i.property)
      have hlad := hE3 m hm (Nat.succ_le_of_lt hi)
      rw [hTP, iteratedDerivWithin_fun_neg, norm_neg]
      refine le_trans ?_ (le_max_right _ _)
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, iteratedDerivWithin_zero]
        exact (hlad.2.1 t ht).trans (le_max_left _ _)
      · exact ((hlad.2.2 n hn le_rfl t ht).trans
          (mul_le_mul_of_nonneg_left (hL n i.val (Nat.succ_le_of_lt hi))
            (bao_masterConst_nonneg h411 n))).trans
          (le_max_right _ _)

/-- `Ω_m` is bounded at every order, from row E6. -/
private theorem base_Omega_self {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {Cm : ℕ → ℝ}
    (h411 : LadderBounds W P B ε N1 k S Cm) {m : ℕ} (hm : 1 ≤ m) (hN : N P N1 m ≠ 0)
    (L : ℕ → ℝ)
    (hL : ∀ kk l : ℕ, m + 1 ≤ l → ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (fun j ↦ if m + 1 ≤ j then S.sigma m * clockQuot S.sigma m j else 0) l kk ≤ L kk) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.Omega m) := by
  have hsm : ContDiffOn ℝ ∞ (S.Omega m) (Ico (S.tIn m) S.Tstar) := (hS.junctions.1 m hm).2.2.2.2.2
  have hσ : S.sigma (m - 1) ≠ 0 := (hS.d.2.2.2.2.2 (m - 1)).ne'
  have hOY : S.Omega m = fun t ↦ ((N P N1 m / S.sigma (m - 1)) •
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) (S.Ytop P N1 m t) := by
    funext t
    simp [SkeletonReadout.Ytop, SkeletonReadout.OmegaHat, e]
    field_simp
  refine bao_of_cover hsm (ι := {l : ℕ // m ≤ l}) (fun i ↦ S.tIn i.val) (fun i ↦ S.tB i.val)
    (fun i ↦ tiling_window W P ε N1 k S hS.b m i.val hm i.property) (fun t ht ↦ ?_) (fun n ↦ ?_)
  · obtain ⟨l, hl, ht'⟩ := tiling_cover W P ε N1 k S hS.b m hm t ht
    exact ⟨⟨l, hl⟩, ht'⟩
  · obtain ⟨-, -, hrows⟩ := h411 n
    obtain ⟨-, -, -, -, -, -, hE6, -⟩ := hrows m hm
    obtain ⟨_, hwin2, -⟩ := tiling_window W P ε N1 k S hS.b m m hm le_rfl
    obtain ⟨B6, hB6⟩ := base_E6_clm hwin2 hE6
      ((N P N1 m / S.sigma (m - 1)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)
    refine ⟨max B6 (max (W.CW * S.sigma m) (Cm n * L n)), fun i t ht ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le i.property with hi | hi
    · have hi' : i.val = m := hi.symm
      rw [hi', hOY]
      exact (hB6 t (hi' ▸ ht)).trans (le_max_left _ _)
    · obtain ⟨-, -, hrows'⟩ := h411 n
      obtain ⟨-, -, -, -, hE4, -⟩ := hrows' i.val (hm.trans i.property)
      have hlad := hE4 m hm (Nat.succ_le_of_lt hi)
      refine le_trans ?_ (le_max_right _ _)
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, iteratedDerivWithin_zero]
        exact (hlad.2.1 t ht).trans (le_max_left _ _)
      · exact ((hlad.2.2 n hn le_rfl t ht).trans
          (mul_le_mul_of_nonneg_left (hL n i.val (Nat.succ_le_of_lt hi))
            (bao_masterConst_nonneg h411 n))).trans
          (le_max_right _ _)

end RowsSelf

section Items

/-- The base inputs of part A3 at stage `m`: the quantities from which the others are built are
bounded at every order on `[t_in(m), T*)`. -/
structure BaseInputs (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) :
    Prop where
  /-- The stirring angle is bounded at every order. -/
  psiB : IsBoundedAllOrders (S.tIn m) S.Tstar S.psi
  /-- The stirring rate is bounded at every order. -/
  psidotB : IsBoundedAllOrders (S.tIn m) S.Tstar S.psidot
  /-- The angles `φ_j`, `1 ≤ j ≤ m`, are bounded at every order. -/
  phiB : ∀ j : ℕ, 1 ≤ j → j ≤ m → IsBoundedAllOrders (S.tIn m) S.Tstar (S.phi j)
  /-- The lengths `|ζ_j|`, `1 ≤ j ≤ m`, are bounded at every order. -/
  zetaNormB : ∀ j : ℕ, 1 ≤ j → j ≤ m → IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ ‖S.zeta j t‖)
  /-- `|ζ_m|⁻¹` is bounded at every order. -/
  zetaNormInvB : IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ ‖S.zeta m t‖⁻¹)
  /-- The vorticities `Ω_j`, `1 ≤ j ≤ m`, are bounded at every order. -/
  OmegaB : ∀ j : ℕ, 1 ≤ j → j ≤ m → IsBoundedAllOrders (S.tIn m) S.Tstar (S.Omega j)
  /-- The amplitudes `P_j`, `1 ≤ j ≤ m`, are bounded at every order. -/
  PampB : ∀ j : ℕ, 1 ≤ j → j ≤ m → IsBoundedAllOrders (S.tIn m) S.Tstar (S.Pamp j)
  /-- Every ramp is bounded at every order. -/
  rampB : ∀ j : ℕ, IsBoundedAllOrders (S.tIn m) S.Tstar (S.ramp P N1 k j)
  /-- The covectors are in polar form `ζ_j = |ζ_j| ê(φ_j)` there. -/
  polarB : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t ∈ Ico (S.tIn m) S.Tstar,
    S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)

/-- The tilts `j ≤ m` are bounded at every order. -/
private theorem item_tilt {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) (j : ℕ) (hj : j ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.tilt j) := by
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    change IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦
        if (0 : ℕ) = 0 then -S.psi t else S.phi 0 t)
    simp only [ite_true]
    exact bao_neg h.psiB
  · have : S.tilt j = S.phi j := by
      funext t
      simp [SkeletonReadout.tilt, Nat.pos_iff_ne_zero.mp hj0]
    rw [this]
    exact h.phiB j hj0 hj

/-- The directions `ê_j` are bounded at every order. -/
private theorem item_ehat {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) (j : ℕ) (hj : j ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.ehat j) := by
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    change IsBoundedAllOrders (S.tIn m) S.Tstar
      (fun t ↦ if (0 : ℕ) = 0 then Mat2.unitAt (-S.psi t) else Mat2.unitAt (S.phi 0 t))
    simp only [ite_true]
    exact bao_unitAt (bao_neg h.psiB)
  · have : S.ehat j = fun t ↦ Mat2.unitAt (S.phi j t) := by
      funext t
      simp [SkeletonReadout.ehat, Nat.pos_iff_ne_zero.mp hj0]
    rw [this]
    exact bao_unitAt (h.phiB j hj0 hj)

/-- The angles between layers are bounded at every order. -/
private theorem item_thetaPair {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.thetaPair i j) :=
  bao_sub (item_tilt h j hj) (item_tilt h i hi)

/-- The covectors are bounded at every order. -/
private theorem item_zeta {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.zeta j) :=
  bao_congr (h.polarB j hj1 hj) (bao_smul (h.zetaNormB j hj1 hj) (bao_unitAt (h.phiB j hj1 hj)))

/-- The gradient amplitudes are bounded at every order. -/
private theorem item_Aamp {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) (j : ℕ) (hj : j ≤ m) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.Aamp P N1 j) := by
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    change IsBoundedAllOrders (S.tIn m) S.Tstar
      (fun t ↦ if (0 : ℕ) = 0 then P.A0 else N P N1 0 * ‖S.zeta 0 t‖ * S.Pamp 0 t)
    simp only [ite_true]
    exact bao_const P.A0 _ _
  · have : S.Aamp P N1 j = fun t ↦ N P N1 j * ‖S.zeta j t‖ * S.Pamp j t := by
      funext t
      simp [SkeletonReadout.Aamp, Nat.pos_iff_ne_zero.mp hj0]
    rw [this]
    exact bao_mul (bao_const_mul (N P N1 j) (h.zetaNormB j hj0 hj)) (h.PampB j hj0 hj)

/-- The gradient below is bounded at every order. -/
private theorem item_Gbelow {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) :
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.Gbelow P N1 k m) := by
  change IsBoundedAllOrders (S.tIn m) S.Tstar
    (fun t ↦ -∑ j ∈ Finset.range m, (S.ramp P N1 k j t * S.Aamp P N1 j t) • S.ehat j t)
  exact bao_neg (bao_sum (Finset.range m) fun j hjm ↦
    bao_smul (bao_mul (h.rampB j) (item_Aamp h j (Finset.mem_range.mp hjm).le))
      (item_ehat h j (Finset.mem_range.mp hjm).le))

/-- The strain below is bounded at every order. -/
private theorem item_Dbelow {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) :
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.Dbelow P N1 k m) := by
  change IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ S.psidot t • Mat2.rotGen +
    ∑ j ∈ Finset.Ico 1 m, (S.ramp P N1 k j t * S.Omega j t) •
      Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t))
  refine bao_add (bao_smul h.psidotB (bao_const Mat2.rotGen _ _))
    (bao_sum (Finset.Ico 1 m) fun j hjm ↦ ?_)
  obtain ⟨hj1, hjm'⟩ := Finset.mem_Ico.mp hjm
  exact bao_smul (bao_mul (h.rampB j) (h.OmegaB j hj1 hjm'.le))
    (bao_outer (bao_perp (item_ehat h j hjm'.le)) (item_ehat h j hjm'.le))

/-- The effective gradient is bounded at every order. -/
private theorem item_calG {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) :
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.calG P N1 k m) := by
  change IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ ∑ i ∈ Finset.range m,
    S.ramp P N1 k i t * S.Aamp P N1 i t * Real.sin (S.thetaPair i m t))
  exact bao_sum (Finset.range m) fun i him ↦
    bao_mul (bao_mul (h.rampB i) (item_Aamp h i (Finset.mem_range.mp him).le))
      (bao_sin (item_thetaPair h i m (Finset.mem_range.mp him).le le_rfl))

/-- `â` is bounded at every order. -/
private theorem item_ahat {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) :
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.ahat P N1 k m) := by
  have : S.ahat P N1 k m = fun t ↦ S.calG P N1 k m t * ‖S.zeta m t‖⁻¹ * (S.sigma (m - 1))⁻¹ := by
    funext t
    simp only [SkeletonReadout.ahat]
    rw [div_eq_mul_inv, mul_inv, mul_assoc]
  rw [this]
  exact bao_mul (bao_mul (item_calG h) h.zetaNormInvB) (bao_const _ _ _)

/-- `b̂` is bounded at every order. -/
private theorem item_bhat {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) (hm : 1 ≤ m) :
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.bhat m) := by
  change IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ S.sigma (m - 1) * (S.zeta m t) 0)
  exact bao_const_mul _ (bao_coord (item_zeta h m hm le_rfl) 0)

/-- `Bamp` is bounded at every order. -/
private theorem item_Bamp {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : BaseInputs P N1 k S m) (hm : 1 ≤ m) :
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.Bamp P N1 m) := by
  have : S.Bamp P N1 m = fun t ↦ S.Omega m t * ((N P N1 m ^ 2)⁻¹ * (‖S.zeta m t‖⁻¹) ^ 2) := by
    funext t
    simp only [SkeletonReadout.Bamp]
    rw [div_eq_mul_inv, mul_inv, inv_pow]
  rw [this]
  exact bao_mul (h.OmegaB m hm le_rfl) (bao_const_mul _ (bao_pow h.zetaNormInvB 2))

end Items

section Main
open AffineCore.StageAnalysis

/-- The steering weights are nonnegative. -/
theorem main_steerWeight_nonneg {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible)
    (j : ℕ) (_hj : 1 ≤ j) : 0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j := by
  unfold steerWeight SkeletonReadout.varpi tiltAmplitude
  split_ifs with h
  · exact mul_nonneg (mul_nonneg hP.cLam_pos.le hP.Lambda1_pos.le) hP.sStar_pos.le
  · have hσ := hS.d.2.2.2.2.2
    have key : ∀ L a b : ℝ, 0 < a → 0 < b → 0 ≤ L * (L * a / b) := by
      intro L a b ha hb
      have : L * (L * a / b) = L ^ 2 * a / b := by ring
      rw [this]
      positivity
    simp only [stageTilt, ite_eq_right h]
    exact key _ _ _ (hσ _) (hσ _)

/-- From Lemma 4.18, every clock sum converges. -/
private theorem main_clockSummable {A : Letters} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (h18 : CrossStageSums A P N1 k S) (i n : ℕ) :
    ClockSummable S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hm : 1 ≤ max i 1 := le_max_right _ _
    obtain ⟨-, hb⟩ := h18.1 (max i 1) hm
    exact (hb.1 0 (Nat.zero_le _) i (le_max_left _ _)).1
  · exact (h18.2.2 n hn i).2.1

/-- The base inputs `BaseInputs` at stage `m`, from Proposition 4.11 and Lemma 4.18. -/
theorem main_inputs {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S)
    (hP : P.Admissible) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Cm : ℕ → ℝ} (h411 : LadderBounds W P B ε N1 k S Cm) (h18 : CrossStageSums A P N1 k S)
    {m : ℕ} (hm : 1 ≤ m) : BaseInputs P N1 k S m := by
  have h18d : CrossStageSummable A P N1 k S := h18.2.2
  have hcs := main_clockSummable h18
  have hσ : ∀ j, 0 < S.sigma j := hS.d.2.2.2.2.2
  have hXpos := bao_rateX_pos hS
  have hX : ∀ j, 1 ≤ j → 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j :=
    fun j hj ↦ (hXpos j hj).le
  have hlam := main_steerWeight_nonneg hS hP
  have hNj : ∀ j, 1 ≤ j → N P N1 j ≠ 0 := by
    intro j hj hN0
    have hA : (1 - ε) * S.sigma j ^ 2 ≤ S.Aamp P N1 j (S.tB j) := (hS.d.2.2.2.1 j hj).2.2.1
    have hA0 : S.Aamp P N1 j (S.tB j) = 0 := by
      have hj0 : j ≠ 0 := by omega
      simp [SkeletonReadout.Aamp, hj0, hN0]
    have hσ2 : 0 < S.sigma j ^ 2 := pow_pos (hσ j) 2
    nlinarith
  have hpsi := bao_psi hS Cm h411 h18d hlam m hm
  have hOmega : ∀ j : ℕ, 1 ≤ j → j ≤ m → IsBoundedAllOrders (S.tIn m) S.Tstar (S.Omega j) := by
    intro j hj hjm
    rcases Nat.eq_or_lt_of_le hjm with hjm' | hjm'
    · subst hjm'
      exact base_Omega_self hS h411 hm (hNj j hj) (fun kk ↦
          S.sigma j * clockSum S.sigma _ j kk)
        (fun kk l _ ↦ bao_ladderSum_E4 hσ hX (hcs j kk) l)
    · exact base_Omega_lt hS h411 hm hj (Nat.succ_le_of_lt hjm')
        (fun kk ↦ S.sigma j * clockSum S.sigma _ j kk)
        (fun kk l _ ↦ bao_ladderSum_E4 hσ hX (hcs j kk) l)
  have hcq : ∀ q : ℕ, 1 ≤ q →
      0 ≤ (1 + 2 * ε) * S.Pamp q (S.tB q) * (S.sigma (q - 1) / S.sigma q) := by
    intro q hq
    have htB : S.tB q ∈ S.Iwin q := by
      obtain ⟨-, -, hstage, -⟩ := hS.b
      obtain ⟨h1, h2, h3, -, h5, -⟩ := hstage q hq
      exact ⟨by linarith, h5⟩
    have hΘ : S.Theta q (S.tB q) < 0 := ((hS.c q hq).2 (S.tB q) htB).2.2.2.2.2.2.2.2.2.1
    have hPq : 0 ≤ S.Pamp q (S.tB q) := by
      change 0 ≤ -S.Theta q (S.tB q)
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) hPq) (div_nonneg (hσ _).le (hσ _).le)
  have hTheta : IsBoundedAllOrders (S.tIn m) S.Tstar (S.Theta m) :=
    base_Theta_self hS h411 hm
      (fun kk ↦ (1 + 2 * ε) * S.Pamp m (S.tB m) * (S.sigma (m - 1) / S.sigma m) *
        (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ^ kk + clockSum S.sigma _ m kk))
      (fun kk l _ ↦ bao_ladderSum_E3 hσ hX hm (hcq m hm) (hcs m kk) l)
  have hPamp : ∀ j : ℕ, 1 ≤ j → j ≤ m → IsBoundedAllOrders (S.tIn m) S.Tstar (S.Pamp j) := by
    intro j hj hjm
    rcases Nat.eq_or_lt_of_le hjm with hjm' | hjm'
    · subst hjm'
      exact bao_neg hTheta
    · exact base_Pamp_lt hS h411 hm hj (Nat.succ_le_of_lt hjm')
        (fun kk ↦ (1 + 2 * ε) * S.Pamp j (S.tB j) * (S.sigma (j - 1) / S.sigma j) *
          (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j ^ kk + clockSum S.sigma _ j kk))
        (fun kk l _ ↦ bao_ladderSum_E3 hσ hX hj (hcq j hj) (hcs j kk) l)
  refine ⟨hpsi, bao_psidot hS Cm h411 h18d hlam m hm, ?_, ?_, ?_, hOmega, hPamp, ?_, ?_⟩
  · intro j hj hjm
    have hj0 : j ≠ 0 := by omega
    refine bao_congr (g := fun t ↦ S.thetaPair 0 j t - S.psi t) (fun t _ ↦ ?_)
      (bao_sub (bao_thetaPair0 hS Cm h411 hcs m j hm hj hjm) hpsi)
    simp [SkeletonReadout.thetaPair, SkeletonReadout.tilt, hj0]
  · intro j hj hjm
    rcases Nat.eq_or_lt_of_le hj with hj1 | hj1
    · subst hj1
      exact (bao_zetaNorm_one hS m hm).1
    · exact bao_zetaNorm hS hε1 Cm h411 hcs m j hm (Nat.succ_le_of_lt hj1) hjm
  · rcases Nat.eq_or_lt_of_le hm with hm1 | hm1
    · subst hm1
      exact (bao_zetaNorm_one hS 1 le_rfl).2
    · exact bao_zetaNormInv hS hε1 Cm h411 hcs m m hm (Nat.succ_le_of_lt hm1) le_rfl
  · intro j
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have : S.ramp P N1 k 0 = fun _ ↦ (1 : ℝ) := by rfl
      rw [this]
      exact bao_const _ _ _
    · have : S.ramp P N1 k j = fun t ↦ P.eta (S.Gam P N1 k j * (t - S.tIn j)) := by
        funext t
        simp [SkeletonReadout.ramp, Nat.pos_iff_ne_zero.mp hj0]
      rw [this]
      exact bao_profile P.eta hP.eta_smooth _ _
  · intro j hj hjm t ht
    have htj : t ∈ S.Iwin j :=
      ⟨(TimeRegularity.SizesZ1Closed.tIn_mono W P ε N1 k S hS.b j m hj hjm).trans ht.1, ht.2⟩
    exact ((hS.c j hj).2 t htj).1

/-- Part A3 at stage `m` from the base inputs. -/
theorem main_thm_A_A3 {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S)
    (hP : P.Admissible) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Cm : ℕ → ℝ} (h411 : LadderBounds W P B ε N1 k S Cm) (h18 : CrossStageSums A P N1 k S)
    {C : ℕ → ℝ} (hC : ∀ n : ℕ, Cm n ≤ C n) {m : ℕ} (hm : 1 ≤ m) : AllOrdersControl P
        N1 k S C m := by
  have hX : ∀ j, 1 ≤ j → 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j :=
    fun j hj ↦ (bao_rateX_pos hS j hj).le
  have hlam := main_steerWeight_nonneg hS hP
  obtain ⟨hsm, hpsi⟩ := base_psi hS Cm h411 h18.2.2 hlam
  have I := main_inputs hS hP hε0 hε1 h411 h18 hm
  have hD := item_Dbelow I
  obtain ⟨hM, hMinv⟩ := bao_frame hS hm hD
  refine ⟨⟨hsm, fun n hn ↦ ⟨(hpsi n hn).1, fun t ht ↦ ((hpsi n hn).2 t ht).trans ?_⟩⟩,
    base_psidot hS, hD, hM, hMinv, item_zeta I m hm le_rfl,
      item_Gbelow I, item_ahat I,
    item_bhat I hm, ?_, I.OmegaB m hm le_rfl, item_Bamp I hm, I.rampB m⟩
  · exact mul_le_mul_of_nonneg_right (hC n)
      (psi_crossSum_nonneg hlam hX n)
  · exact bao_congr (g := fun t ↦ -S.Pamp m t) (fun t _ ↦ by simp [SkeletonReadout.Pamp])
      (bao_neg (I.PampB m hm le_rfl))

end Main

end AllOrdersControl

open TimeRegularity.AllOrdersControl in
/-- Part A3 of Theorem A at stage `m`, from Proposition 4.11 with its master constants and Lemma
4.18. -/
theorem AllOrdersControl.proof (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (h : StdHypS W P B ε N1 k S)
    (Cm : ℕ → ℝ) (h411 : LadderBounds W P B ε N1 k S Cm) (h18 : CrossStageSums A P N1 k S)
    (m : ℕ) (hm : 1 ≤ m) : AllOrdersControl P N1 k S Cm m := by
  have hS : ReadoutFacts W P ε N1 k S := h.facts
  have hquarter : ε ≤ 1 / 4 := h.eps_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : ε < 1 := by linarith
  exact main_thm_A_A3 hS h.admissible h.eps_pos.le hε1 h411 h18 (fun n ↦ le_rfl) hm

end AffineCore.TimeRegularity
