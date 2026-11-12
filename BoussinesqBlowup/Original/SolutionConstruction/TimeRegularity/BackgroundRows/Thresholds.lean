/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Complex.ExponentialBounds

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanBounds

/-!
# The regularity threshold and the junk ratio

Defines the time rate `rate` of a layer, the regularity threshold `NthrReg` above which the rate
bounds of `nthrReg_eventually` and `nthrReg_junk_eventually` hold (`nthrReg_spec`,
`nthrReg_junk_spec`), and the ratio `JunkRatio` of the summed time rate constants of the layers
below a layer to a small power of the frequency below. Proves the frequency ladder of a planar
tower (`junkRatio_ladder_of_core`) and the descent of its layer exponents from `1 / 80`
(`junkRatio_beta_of_core`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

namespace Reg

variable (T : TowerData κ Pr)

/-- The time rate of layer `m`, its gauge plus `sqrt (κ Aflat4 m)`. -/
@[expose] def rate (Cg : ℝ → ℝ) (m : ℕ) : ℝ := T.gaugeJ Cg m + Real.sqrt (κ * T.Aflat4 m)

end Reg

open Reg

/-- The structured rate `Kreg (log N)^E Nprev^3` is at most a power of `log N` when `Nprev` is at
most the gauge. -/
theorem nthrReg_eventually_aux_unit (Pr : Profiles) (Cg : ℝ → ℝ) (β : ℝ) :
    ∃ A a : ℝ, 0 ≤ A ∧ 0 ≤ a ∧ ∀ N : ℝ, 3 ≤ N → ∀ Nprev : ℝ, 1 ≤ Nprev → Nprev ≤ Real.log N ^ Cg β →
      ∀ j ≤ Tower.m0β β, |Layer.Kreg j β * Real.log N ^ EregS7 Pr Cg j β * Nprev ^ 3| ≤
        A * Real.log N ^ a := by
  classical
  set A : ℝ := ∑ i ∈ Finset.range (Tower.m0β β + 1), |Layer.Kreg i β|
  set a : ℝ := (∑ i ∈ Finset.range (Tower.m0β β + 1), |EregS7 Pr Cg i β|) + 3 * |Cg β| with ha
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨A, a, hA0, by rw [ha]; positivity, fun N hN Nprev h1 h2 j hj ↦ ?_⟩
  have hNpos : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9; linarith
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hjmem : j ∈ Finset.range (Tower.m0β β + 1) := Finset.mem_range.2 (by omega)
  have hK : |Layer.Kreg j β| ≤ A :=
    Finset.single_le_sum (f := fun i ↦ |Layer.Kreg i β|) (fun i _ ↦ abs_nonneg _) hjmem
  have hE : EregS7 Pr Cg j β ≤ ∑ i ∈ Finset.range (Tower.m0β β + 1), |EregS7 Pr Cg i β| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |EregS7 Pr Cg i β|)
      (fun i _ ↦ abs_nonneg _) hjmem)
  have hrE : Real.log N ^ EregS7 Pr Cg j β ≤
      Real.log N ^ (∑ i ∈ Finset.range (Tower.m0β β + 1), |EregS7 Pr Cg i β|) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hE
  have hNp3 : Nprev ^ 3 ≤ Real.log N ^ (3 * |Cg β|) := by
    have h3 : Nprev ^ 3 ≤ (Real.log N ^ Cg β) ^ 3 := by gcongr
    refine h3.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by push_cast; nlinarith [le_abs_self (Cg β)])
  have hrpos : 0 ≤ Real.log N ^ EregS7 Pr Cg j β := Real.rpow_nonneg hlog0 _
  have hNp0 : 0 ≤ Nprev ^ 3 := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hrpos, abs_of_nonneg hNp0]
  calc |Layer.Kreg j β| * Real.log N ^ EregS7 Pr Cg j β * Nprev ^ 3
      ≤ A * Real.log N ^ (∑ i ∈ Finset.range (Tower.m0β β + 1), |EregS7 Pr Cg i β|) * Real.log N ^
        (3 * |Cg β|) := by
        gcongr
    _ = A * Real.log N ^ a := by
        rw [ha, Real.rpow_add (by linarith), mul_assoc]

/-- For large `N` the structured rate raised to `m0 + 1` times `N^(-13β/8)` is at most `N^(-3β/2)`,
and the gauge is at most `N^(β/4)`. -/
theorem nthrReg_eventually (Pr : Profiles) (Cg : ℝ → ℝ) (β : ℝ) (hβ : 0 < β) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (∀ (Nprev : ℝ), 1 ≤ Nprev → Nprev ≤ Real.log N ^ Cg β → ∀ j ≤ Tower.m0β β,
        (Layer.Kreg j β * Real.log N ^ EregS7 Pr Cg j β * Nprev ^ 3) ^ (Tower.m0β β + 1) * N ^
          (-(13 / 8 * β)) ≤
          N ^ (-(3 / 2 * β))) ∧
      Real.log N ^ Cg β ≤ N ^ (β / 4) := by
  obtain ⟨A, a, hA0, _, hunit⟩ := nthrReg_eventually_aux_unit Pr Cg β
  have E1 := Tower.absExplicit_eventually_evt_aux (a * (Tower.m0β β + 1)) (β / 8)
      (A ^ (Tower.m0β β + 1) + 1)
    (by positivity) (by positivity)
  have E2 := Tower.absExplicit_eventually_evt_aux (|Cg β|) (β / 4) 1 (by positivity) (by norm_num)
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.1 ((E1.and E2).and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨e1, e2⟩, hN3⟩ := hN₀ N hN
  have hNpos : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9; linarith
  have hlog0 : 0 ≤ Real.log N := by linarith
  refine ⟨fun Nprev h1 h2 j hj ↦ ?_, ?_⟩
  · have hu := hunit N hN3 Nprev h1 h2 j hj
    set u := Layer.Kreg j β * Real.log N ^ EregS7 Pr Cg j β * Nprev ^ 3
    have hpow : u ^ (Tower.m0β β + 1) ≤ (A ^ (Tower.m0β β + 1) + 1) * Real.log N ^
        (a * (Tower.m0β β + 1)) := by
      calc u ^ (Tower.m0β β + 1) ≤ |u| ^ (Tower.m0β β + 1) := by rw [← abs_pow]; exact le_abs_self _
        _ ≤ (A * Real.log N ^ a) ^ (Tower.m0β β + 1) := by gcongr
        _ = A ^ (Tower.m0β β + 1) * Real.log N ^ (a * (Tower.m0β β + 1)) := by
            rw [mul_pow, ← Real.rpow_natCast (Real.log N ^ a), ← Real.rpow_mul hlog0];
                push_cast; ring_nf
        _ ≤ (A ^ (Tower.m0β β + 1) + 1) * Real.log N ^ (a * (Tower.m0β β + 1)) := by
            have : 0 ≤ Real.log N ^ (a * (Tower.m0β β + 1)) := Real.rpow_nonneg hlog0 _
            nlinarith
    have eq : N ^ (-(3 / 2 * β)) = N ^ (β / 8) * N ^ (-(13 / 8 * β)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    rw [eq]
    exact mul_le_mul_of_nonneg_right (hpow.trans e1) (Real.rpow_nonneg hNpos.le _)
  · rw [one_mul] at e2
    exact (Real.rpow_le_rpow_of_exponent_le hlog1 (le_abs_self _)).trans e2

/-- For large `N` the summed rate constants of the halving chain times `log N` are at most
`N^(1/5)`. -/
theorem nthrReg_junk_eventually (Pr : Profiles) (Cg : ℝ → ℝ) (β : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      Real.log N * ∑ β' ∈ Layer.halvingChain (β / 2),
        ∑ j ∈ Finset.range (Tower.m0β (β / 2) + Layer.kmaxβ (β / 2) + 2),
        Layer.CfAt Pr Cg β' j * Real.log N ^ Layer.CfAt Pr Cg β' j ≤ N ^ (1 / 5 : ℝ) := by
  classical
  set B := Layer.halvingChain (β / 2) with hB
  set R := Finset.range (Tower.m0β (β / 2) + Layer.kmaxβ (β / 2) + 2) with hR
  set M : ℝ := (B.card : ℝ) * (R.card : ℝ) + 1 with hM
  have hM0 : 0 < M := by positivity
  have E : ∀ᶠ N : ℝ in Filter.atTop, ∀ β' ∈ B, ∀ j ∈ R,
      (M * (|Layer.CfAt Pr Cg β' j| + 1)) * Real.log N ^ (|Layer.CfAt Pr Cg β' j| + 1) ≤
        N ^ (1 / 5 : ℝ) :=
    (Finset.eventually_all _).2 fun β' _ ↦ (Finset.eventually_all _).2 fun j _ ↦
      Tower.absExplicit_eventually_evt_aux _ (1 / 5) _ (by norm_num) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (E.and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨e, hN3⟩ := hN₀ N hN
  have hNpos : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9; linarith
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hq : 0 ≤ N ^ (1 / 5 : ℝ) := Real.rpow_nonneg hNpos.le _
  have hterm : ∀ β' ∈ B, ∀ j ∈ R,
      Real.log N * (Layer.CfAt Pr Cg β' j * Real.log N ^ Layer.CfAt Pr Cg β' j) ≤
        N ^ (1 / 5 : ℝ) / M := by
    intro β' hβ' j hj
    set c := Layer.CfAt Pr Cg β' j
    have h1 : c * Real.log N ^ c ≤ |c| * Real.log N ^ |c| := by
      rcases le_or_gt 0 c with h | h
      · rw [abs_of_nonneg h]
      · have : c * Real.log N ^ c ≤
            0 := mul_nonpos_of_nonpos_of_nonneg h.le (Real.rpow_nonneg hlog0 _)
        exact this.trans (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog0 _))
    have h2 : Real.log N * (|c| * Real.log N ^ |c|) = |c| * Real.log N ^ (|c| + 1) := by
      rw [Real.rpow_add_one (by linarith : Real.log N ≠ 0)]; ring
    have h3 : Real.log N * (c * Real.log N ^ c) ≤ |c| * Real.log N ^ (|c| + 1) := by nlinarith
    have e' := e β' hβ' j hj
    have h4 : M * (|c| * Real.log N ^ (|c| + 1)) ≤ N ^ (1 / 5 : ℝ) := by
      have hx : 0 ≤ Real.log N ^ (|c| + 1) := Real.rpow_nonneg hlog0 _
      nlinarith [e', hx, abs_nonneg c]
    rw [le_div_iff₀ hM0]
    calc Real.log N * (c * Real.log N ^ c) * M = M * (Real.log N * (c * Real.log N ^ c)) := by ring
      _ ≤ M * (|c| * Real.log N ^ (|c| + 1)) := mul_le_mul_of_nonneg_left h3 hM0.le
      _ ≤ N ^ (1 / 5 : ℝ) := h4
  rw [Finset.mul_sum]
  calc ∑ β' ∈ B, Real.log N * ∑ j ∈ R, Layer.CfAt Pr Cg β' j * Real.log N ^ Layer.CfAt Pr Cg β' j
      = ∑ β' ∈ B, ∑ j ∈ R, Real.log N *
        (Layer.CfAt Pr Cg β' j * Real.log N ^ Layer.CfAt Pr Cg β' j) := by
        refine Finset.sum_congr rfl fun β' _ ↦ ?_; rw [Finset.mul_sum]
    _ ≤ ∑ _ ∈ B, ∑ _ ∈ R, N ^ (1 / 5 : ℝ) / M :=
        Finset.sum_le_sum fun β' hβ' ↦ Finset.sum_le_sum fun j hj ↦ hterm β' hβ' j hj
    _ = (B.card : ℝ) * (R.card : ℝ) * (N ^ (1 / 5 : ℝ) / M) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ N ^ (1 / 5 : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ hM0, hM]
        nlinarith [hq]

/-- The regularity threshold, the larger of the thresholds of `nthrReg_eventually` and
`nthrReg_junk_eventually`. -/
def NthrReg (Pr : Profiles) (Cg : ℝ → ℝ) (β : ℝ) : ℝ :=
  if h : 0 < β then max (Classical.choose (nthrReg_eventually Pr Cg β h)) (Classical.choose
    (nthrReg_junk_eventually Pr Cg β))
  else 0

/-- Above `NthrReg` the bounds of `nthrReg_eventually` hold. -/
theorem nthrReg_spec (Pr : Profiles) (Cg : ℝ → ℝ) (β N : ℝ) (hβ : 0 < β)
    (hN : NthrReg Pr Cg β ≤ N) :
    (∀ (Nprev : ℝ), 1 ≤ Nprev → Nprev ≤ Real.log N ^ Cg β → ∀ j ≤ Tower.m0β β,
      (Layer.Kreg j β * Real.log N ^ EregS7 Pr Cg j β * Nprev ^ 3) ^ (Tower.m0β β + 1) * N ^
        (-(13 / 8 * β)) ≤
        N ^ (-(3 / 2 * β))) ∧
    Real.log N ^ Cg β ≤ N ^ (β / 4) := by
  unfold NthrReg at hN
  rw [dite_eq_left hβ] at hN
  exact Classical.choose_spec (nthrReg_eventually Pr Cg β hβ) N ((le_max_left _ _).trans hN)

/-- Above `NthrReg` the bound of `nthrReg_junk_eventually` holds. -/
theorem nthrReg_junk_spec (Pr : Profiles) (Cg : ℝ → ℝ) (β N : ℝ) (hβ : 0 < β)
    (hN : NthrReg Pr Cg β ≤ N) :
    Real.log N * ∑ β' ∈ Layer.halvingChain (β / 2),
      ∑ j ∈ Finset.range (Tower.m0β (β / 2) + Layer.kmaxβ (β / 2) + 2),
      Layer.CfAt Pr Cg β' j * Real.log N ^ Layer.CfAt Pr Cg β' j ≤ N ^ (1 / 5 : ℝ) := by
  unfold NthrReg at hN
  rw [dite_eq_left hβ] at hN
  exact Classical.choose_spec (nthrReg_junk_eventually Pr Cg β) N ((le_max_right _ _).trans hN)

/-- The ratio of the summed time rate constants of the layers below `m` to `N (m - 1)^(1/5)`. -/
@[expose] def JunkRatio (Cg : ℝ → ℝ) (T : TowerData κ Pr) (n m : ℕ) : ℝ :=
  (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
      Cf T Cg l j * Real.log (T.N l) ^ Cf T Cg l j) / T.N (m - 1) ^ (1 / 5 : ℝ)

/-- The layer frequencies of a planar tower: their logarithms double from `100` on and the
frequencies square. -/
theorem junkRatio_ladder_of_core {NStar : ℝ → ℝ} {T : TowerData κ Pr} (hT : TowerSpecCore NStar T)
    (hsmall : T.base.N0 ≤ Real.log (T.N 1)) :
    100 ≤ Real.log (T.N 1) ∧
    (∀ n, 1 ≤ n → 2 * Real.log (T.N n) ≤ Real.log (T.N (n + 1))) ∧
    (∀ n, 1 ≤ T.N n) ∧
    (∀ l m, 1 ≤ l → l ≤ m → Real.log (T.N l) ≤ Real.log (T.N m)) ∧
    (∀ n, T.N n ^ 2 ≤ T.N (n + 1)) ∧
    (∀ l m, l ≤ m → T.N l ≤ T.N m) := by
  have hbase := (hT.state 1 le_rfl).S7_base
  have hN0 := hT.N0_ge
  have h316 : (316 : ℝ) ≤ Real.sqrt (κ * T.base.A0) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hN0eq : T.N 0 = T.base.N0 := by unfold TowerData.N; rw [ite_eq_left rfl]
  have h100 : 100 ≤ Real.log (T.N 1) := by linarith
  have hdbl : ∀ n, 1 ≤ n → 2 * Real.log (T.N n) ≤ Real.log (T.N (n + 1)) := fun n hn ↦
    ((hT.state (n + 1) (by omega)).S7_gauge n hn le_rfl).2.2.2
  have hlog1 : ∀ n, 1 ≤ n → 100 ≤ Real.log (T.N n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h100
    | succ k hk ih => have := hdbl k hk; linarith
  have hpos : ∀ n, 0 < T.N n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; rw [hN0eq]; linarith
    · have : T.N n = (T.P n).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
      rw [this]; exact Real.exp_pos _
  have hone : ∀ n, 1 ≤ T.N n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; rw [hN0eq]; linarith
    · exact (Real.log_nonneg_iff (hpos n)).1 (by linarith [hlog1 n hn])
  have hmono : ∀ l m, 1 ≤ l → l ≤ m → Real.log (T.N l) ≤ Real.log (T.N m) := by
    intro l m hl hlm
    induction m, hlm using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => have := hdbl k (by omega); have := hlog1 k (by omega); linarith
  have hsq : ∀ n, T.N n ^ 2 ≤ T.N (n + 1) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have hN1 := hpos 1
      have h0le : T.N 0 ≤ Real.log (T.N 1) := by rw [hN0eq]; exact hsmall
      have hcube := Real.pow_div_factorial_le_exp (Real.log (T.N 1)) (by linarith) 3
      rw [Real.exp_log hN1] at hcube
      have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [h3] at hcube
      have hsq0 : T.N 0 ^ 2 ≤ Real.log (T.N 1) ^ 2 := pow_le_pow_left₀ (hpos 0).le h0le 2
      nlinarith
    · exact (Real.log_le_log_iff (pow_pos (hpos n) 2) (hpos (n + 1))).1
        (by rw [Real.log_pow]; push_cast; linarith [hdbl n hn])
  have hNm : ∀ l m, l ≤ m → T.N l ≤ T.N m := by
    intro l m hlm
    induction m, hlm using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have h1 := hsq k
      have h2 := hone k
      nlinarith
  exact ⟨h100, hdbl, hone, hmono, hsq, hNm⟩

/-- The frequency ladder of a finished tower: `log N 1 ≥ 100`, the log frequencies at least double,
and the frequencies increase with `N n^2 ≤ N (n + 1)`. -/
theorem junkRatio_eventually_aux_ladder (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) :
    100 ≤ Real.log (T.N 1) ∧
    (∀ n, 1 ≤ n → 2 * Real.log (T.N n) ≤ Real.log (T.N (n + 1))) ∧
    (∀ n, 1 ≤ T.N n) ∧
    (∀ l m, 1 ≤ l → l ≤ m → Real.log (T.N l) ≤ Real.log (T.N m)) ∧
    (∀ n, T.N n ^ 2 ≤ T.N (n + 1)) ∧
    (∀ l m, l ≤ m → T.N l ≤ T.N m) :=
  junkRatio_ladder_of_core hT.toCore hT.basesmall.1

/-- The layer exponents of a planar tower descend from `1 / 80` along one halving chain. -/
theorem junkRatio_beta_of_core {NStar : ℝ → ℝ} {T : TowerData κ Pr} (hT : TowerSpecCore NStar T)
    (hβ1 : (T.P 1).β = 1 / 80)
    (l m : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m) :
    0 < (T.P m).β ∧ (T.P m).β ≤ (T.P l).β ∧ (T.P l).β ≤ 1 / 80 ∧
    (T.P l).β ∈ Layer.halvingChain (T.P m).β ∧ Layer.halvingChain (T.P l).β ⊆
      Layer.halvingChain (T.P m).β ∧
    Layer.kmaxβ (T.P l).β ≤ Layer.kmaxβ (T.P m).β ∧
    (∀ n, Layer.Kreg n (T.P l).β ≤ Layer.Kreg n (T.P m).β) ∧
    (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2) = Layer.kmaxβ (T.P m).β := by
  have hm : 1 ≤ m := hl.trans hlm
  have hS := hT.state m hm
  obtain ⟨hβl0, hβl1, h, hh⟩ := hS.beta_dyadic l m hl hlm le_rfl
  obtain ⟨hβm0, _, -⟩ := hS.beta_dyadic m m hm le_rfl le_rfl
  obtain ⟨-, -, h', hh'⟩ := hS.beta_dyadic 1 m le_rfl hm le_rfl
  have hml : (T.P m).β ≤ (T.P l).β := by
    rw [hh]; exact le_mul_of_one_le_left hβm0.le (one_le_pow₀ (by norm_num))
  have e80 : (1 / 80 : ℝ) / (T.P m).β = (2 : ℝ) ^ h' := by grind
  have hhh : h ≤ h' := by
    have : (2 : ℝ) ^ h * (T.P m).β ≤ (2 : ℝ) ^ h' * (T.P m).β := by
      rw [← hh, ← hh', hβ1]; exact hβl1
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (le_of_mul_le_mul_right this hβm0)
  obtain ⟨d, rfl⟩ : ∃ d, h' = h + d := ⟨h' - h, by omega⟩
  have hfl : ∀ k : ℕ, Nat.floor (Real.logb 2 ((2 : ℝ) ^ k)) = k := by
    intro k; rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.floor_natCast]
  have eβl : (1 / 80 : ℝ) / (T.P l).β = (2 : ℝ) ^ d := by grind
  have hmem : (T.P l).β ∈ Layer.halvingChain (T.P m).β := by
    unfold Layer.halvingChain
    rw [e80, hfl]
    refine Finset.mem_image.2 ⟨d, Finset.mem_range.2 (by omega), ?_⟩
    change (1 / 80 : ℝ) / 2 ^ d = (T.P l).β
    have := (div_eq_iff hβl0.ne').1 eβl
    rw [div_eq_iff (by positivity)]
    linarith
  have hsub : Layer.halvingChain (T.P l).β ⊆ Layer.halvingChain (T.P m).β := by
    unfold Layer.halvingChain
    rw [e80, eβl, hfl, hfl]
    exact Finset.image_subset_image (Finset.range_subset_range.2 (by omega))
  have hk : Layer.kmaxβ (T.P l).β ≤ Layer.kmaxβ (T.P m).β := by
    unfold Layer.kmaxβ
    have h1 : 1 / (8 * (T.P l).β) ≤ 1 / (8 * (T.P m).β) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (T.P l).β ^ 2 ≤ 1 / (T.P m).β ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hβm0.le hml 2)
    have h3 := Nat.floor_le_floor h1
    have h4 := Nat.ceil_le_ceil h2
    exact add_le_add (add_le_add (Nat.sub_le_sub_right h3 10) le_rfl)
        (Nat.mul_le_mul (by omega) (by omega))
  have hK : ∀ n, Layer.Kreg n (T.P l).β ≤ Layer.Kreg n (T.P m).β := by
    intro n; unfold Layer.Kreg
    have : ((Layer.kmaxβ (T.P l).β : ℕ) : ℝ) ≤ (Layer.kmaxβ (T.P m).β : ℕ) := by exact_mod_cast hk
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  exact ⟨hβm0, hml, hβl1, hmem, hsub, hk, hK, rfl⟩

end SolutionConstruction
end BoussinesqBlowup
