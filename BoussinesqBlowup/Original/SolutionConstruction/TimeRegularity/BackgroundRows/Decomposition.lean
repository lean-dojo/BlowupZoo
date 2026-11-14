/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Evolution.Tower.Layers
import BoussinesqBlowup.Original.Kit.BiotSavartGlobal
import BoussinesqBlowup.Original.Kit.MixedBounds
import BoussinesqBlowup.Original.TowerEstimates.TheoremR.Rates.ScheduleSizes
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.BackgroundRows.Thresholds
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# The junk ratio and the split of the background

Proves that from some layer on the junk ratio is at most `1` (`junkRatio_eventually`), from the
monotonicity of the layer parameters in `β`. Bounds the time derivatives of Biot–Savart velocities
of switched fields (`timeReg_bgTimeData_aux_A2i`) and splits the background velocity and
temperature of a layer into the stirrer and the older layers
(`timeReg_bgTimeData_aux_A2ii_split`), which bounds the time derivatives of the background
gradients at the origin (`timeReg_bgTimeData_aux_A2ii_site`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg PDE

/-- The parameters `β` decrease with the layer within `(0, 1/80]`, the derivative orders and
constants are monotone, and the jet order is `kmaxβ`. -/
theorem junkRatio_eventually_aux_beta (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (l m : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m) :
    0 < (T.P m).β ∧ (T.P m).β ≤ (T.P l).β ∧ (T.P l).β ≤ 1 / 80 ∧
    (T.P l).β ∈ Layer.halvingChain (T.P m).β ∧ Layer.halvingChain (T.P l).β ⊆
      Layer.halvingChain (T.P m).β ∧
    Layer.kmaxβ (T.P l).β ≤ Layer.kmaxβ (T.P m).β ∧
    (∀ n, Layer.Kreg n (T.P l).β ≤ Layer.Kreg n (T.P m).β) ∧
    (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2) = Layer.kmaxβ (T.P m).β :=
  junkRatio_beta_of_core hT.toCore hT.halving.1 l m hl hlm

/-- A larger `β` has a shorter halving chain. -/
theorem junkRatio_eventually_aux_chain_mono {b b' : ℝ} (hb : 0 < b) (hbb : b ≤ b') :
    Layer.halvingChain b' ⊆ Layer.halvingChain b := by
  unfold Layer.halvingChain
  apply Finset.image_subset_image
  apply Finset.range_subset_range.2
  have h1 : (1 / 80 : ℝ) / b' ≤ (1 / 80) / b := div_le_div_of_nonneg_left (by norm_num) hb hbb
  have h2 : Real.logb 2 ((1 / 80) / b') ≤ Real.logb 2 ((1 / 80) / b) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos (by norm_num) (lt_of_lt_of_le hb hbb)) h1
  have := Nat.floor_le_floor h2
  omega

/-- `kmaxβ` decreases in `β`. -/
theorem junkRatio_eventually_aux_kmax_mono {b b' : ℝ} (hb : 0 < b) (hbb : b ≤ b') :
    Layer.kmaxβ b' ≤ Layer.kmaxβ b := by
  unfold Layer.kmaxβ
  have h1 : 1 / (8 * b') ≤ 1 / (8 * b) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h2 : 1 / b' ^ 2 ≤ 1 / b ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hb.le hbb 2)
  have hf := Nat.floor_le_floor h1
  have hc := Nat.ceil_le_ceil h2
  have h3 : Nat.floor (1 / (8 * b')) - 10 ≤ Nat.floor (1 / (8 * b)) - 10 :=
    Nat.sub_le_sub_right hf 10
  have h4 : (Nat.ceil (1 / b' ^ 2) + 1) * (2 * Nat.ceil (1 / b' ^ 2) + 2) ≤
      (Nat.ceil (1 / b ^ 2) + 1) * (2 * Nat.ceil (1 / b ^ 2) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `m0β` decreases in `β`. -/
theorem junkRatio_eventually_aux_m0_mono {b b' : ℝ} (hb : 0 < b) (hbb : b ≤ b') :
    Tower.m0β b' ≤ Tower.m0β b := by
  unfold Tower.m0β
  have h1 : 1 / (8 * b') ≤ 1 / (8 * b) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  exact Nat.sub_le_sub_right (Nat.floor_le_floor h1) 10

/-- If `m0 (b / 2) < n` then `1 / (4 (n + 11)) < b`. -/
theorem junkRatio_eventually_aux_m0_lt {b : ℝ} (hb : 0 < b) {n : ℕ} (h : Tower.m0β (b / 2) < n) :
    1 / (4 * ((n : ℝ) + 11)) < b := by
  unfold Tower.m0β at h
  have h1 : Nat.floor (1 / (8 * (b / 2))) < n + 10 := by omega
  have h2 : 1 / (8 * (b / 2)) < (n : ℝ) + 11 := by
    have := Nat.lt_of_floor_lt h1
    push_cast at this; linarith
  rw [show 8 * (b / 2) = 4 * b by ring] at h2
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at h2
  linarith

/-- Any finite sum `x ∑ c_i x^c_i` is eventually below `e^(x/5)`. -/
theorem junkRatio_eventually_aux_growth {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → x * ∑ i ∈ s, c i * x ^ c i ≤ Real.exp (x / 5) := by
  have hlo : (fun x : ℝ ↦ ∑ i ∈ s, c i * x ^ (c i + 1)) =o[atTop] fun x ↦ Real.exp (1 / 5 * x) := by
    apply Asymptotics.IsLittleO.fun_sum
    intro i _
    exact (isLittleO_rpow_exp_pos_mul_atTop (c i + 1) (by norm_num)).const_mul_left (c i)
  have hev := hlo.def zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨max X₀ 1, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have h := hX₀ x (le_trans (le_max_left _ _) hx)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  have heq : x * ∑ i ∈ s, c i * x ^ c i = ∑ i ∈ s, c i * x ^ (c i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_add_one hx0.ne']; ring
  rw [heq, show x / 5 = 1 / 5 * x by ring]
  exact (le_abs_self _).trans h

/-- From some layer on the junk ratio is at most `1`. -/
theorem junkRatio_eventually (NStar Cg : ℝ → ℝ) (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ) :
    ∃ m₂ : ℕ, ∀ m, m₂ ≤ m → JunkRatio Cg T n m ≤ 1 := by
  obtain ⟨h100, hdbl, hN1, hlogmono, -, _⟩ := junkRatio_eventually_aux_ladder NStar Cg T hT
  have hCf : ∀ l, Cf T Cg l = Layer.CfAt Pr Cg (T.P l).β := fun l ↦ rfl
  have hCf0 : ∀ b j, 0 ≤ Layer.CfAt Pr Cg b j := fun b j ↦
    (Classical.choose_spec (Layer.nthrRates_spec Pr b (Cg b))).1 j
  have hlog0 : ∀ l, 0 ≤ Real.log (T.N l) := fun l ↦ Real.log_nonneg (hN1 l)
  have hlogbig : ∀ m : ℕ, 1 ≤ m → (100 : ℝ) * 2 ^ (m - 1) ≤ Real.log (T.N m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h100
      · have := ih hk
        have h2 := hdbl k hk
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
        linarith
  have hm_le_log : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Real.log (T.N m) := by
    intro m hm
    have h1 := hlogbig m hm
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [h3] at h2
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (m - 1)]
  have hhalf : ∀ m, 2 ≤ m → (T.P (m - 1)).β / 2 ≤ (T.P m).β := by
    intro m hm
    obtain ⟨hβ1, hβ2, hrule⟩ := hT.halving
    have hβpos : 0 < (T.P (m - 1)).β :=
      (junkRatio_eventually_aux_beta NStar Cg T hT (m - 1) (m - 1) (by omega) le_rfl).1
    rcases Nat.lt_or_ge m 3 with h3 | h3
    · have : m = 2 := by omega
      subst this
      have e1 : (T.P 1).β = 1 / 80 := hβ1
      have e2 : (T.P 2).β = 1 / 80 := hβ2
      change (T.P 1).β / 2 ≤ (T.P 2).β
      rw [e1, e2]; norm_num
    · obtain ⟨hyes, hno⟩ := hrule (m - 2) (by omega)
      have e1 : m - 2 + 1 = m - 1 := by omega
      have e2 : m - 2 + 2 = m := by omega
      rw [e1, e2] at hyes hno
      by_cases hE : SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (m - 1)
          ((T.P (m - 1)).β / 2)
      · have h' : (T.P m).β = (T.P (m - 1)).β / 2 := hyes hE
        rw [h']
      · have h' : (T.P m).β = (T.P (m - 1)).β := hno hE
        rw [h']; linarith
  suffices key : ∃ m₂ : ℕ, 2 ≤ m₂ ∧ ∀ m, m₂ ≤ m →
      (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
        Cf T Cg l j * Real.log (T.N l) ^ Cf T Cg l j) ≤ T.N (m - 1) ^ (1 / 5 : ℝ) by
    obtain ⟨m₂, -, h⟩ := key
    refine ⟨m₂, fun m hm ↦ ?_⟩
    unfold JunkRatio
    rw [div_le_one (Real.rpow_pos_of_pos (by linarith [hN1 (m - 1)]) _)]
    exact h m hm
  have hcmp : ∀ m, 2 ≤ m → ∀ (b : ℝ), 0 < b → b ≤ (T.P m).β →
      ∀ J : ℕ, n + Layer.kmaxβ (T.P m).β + 2 ≤ J →
      (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
        Cf T Cg l j * Real.log (T.N l) ^ Cf T Cg l j) ≤
      ((m : ℝ) - 1) * ∑ b' ∈ Layer.halvingChain b, ∑ j ∈ Finset.range J,
        Layer.CfAt Pr Cg b' j * Real.log (T.N (m - 1)) ^ Layer.CfAt Pr Cg b' j := by
    intro m hm b hb hbm J hJ
    set x := Real.log (T.N (m - 1))
    have hx0 : 0 ≤ x := hlog0 _
    set G := ∑ b' ∈ Layer.halvingChain b, ∑ j ∈ Finset.range J,
        Layer.CfAt Pr Cg b' j * x ^ Layer.CfAt Pr Cg b' j with hG
    have hterm : ∀ l ∈ Finset.Ico 1 m, (∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
        Cf T Cg l j * Real.log (T.N l) ^ Cf T Cg l j) ≤ G := by
      intro l hl
      obtain ⟨hl1, hlm⟩ := Finset.mem_Ico.1 hl
      obtain ⟨-, -, -, hmem, -⟩ := junkRatio_eventually_aux_beta NStar Cg T hT l m hl1 hlm.le
      have hmem' : (T.P l).β ∈ Layer.halvingChain b :=
        junkRatio_eventually_aux_chain_mono hb hbm hmem
      have hlx : Real.log (T.N l) ≤ x := hlogmono l (m - 1) hl1 (by omega)
      rw [hCf]
      calc ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
              Layer.CfAt Pr Cg (T.P l).β j * Real.log (T.N l) ^ Layer.CfAt Pr Cg (T.P l).β j
          ≤ ∑ j ∈ Finset.range J, Layer.CfAt Pr Cg (T.P l).β j * x ^
            Layer.CfAt Pr Cg (T.P l).β j := by
            refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hJ) fun j _ _ ↦
                mul_nonneg (hCf0 _ j) (Real.rpow_nonneg hx0 _))
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hlog0 l) hlx (hCf0 _ j)) (hCf0 _ j)
        _ ≤ G := by
            rw [hG]
            exact Finset.single_le_sum (f := fun b' ↦ ∑ j ∈ Finset.range J,
                Layer.CfAt Pr Cg b' j * x ^ Layer.CfAt Pr Cg b' j)
              (fun b' _ ↦ Finset.sum_nonneg fun j _ ↦
                mul_nonneg (hCf0 b' j) (Real.rpow_nonneg hx0 _)) hmem'
    calc (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
          Cf T Cg l j * Real.log (T.N l) ^ Cf T Cg l j) ≤ ∑ _ ∈ Finset.Ico 1 m,
            G := Finset.sum_le_sum hterm
      _ = ((m : ℝ) - 1) * G := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul];
              push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
  have hGnn : ∀ (b x : ℝ), 0 ≤ x → ∀ J : ℕ, 0 ≤ ∑ b' ∈ Layer.halvingChain b, ∑ j ∈ Finset.range J,
      Layer.CfAt Pr Cg b' j * x ^ Layer.CfAt Pr Cg b' j := fun b x hx J ↦
    Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hCf0 b' j) (Real.rpow_nonneg hx _)
  by_cases hA : ∃ m₁, 1 ≤ m₁ ∧ n ≤ Tower.m0β ((T.P m₁).β / 2)
  · obtain ⟨m₁, hm₁, hn⟩ := hA
    refine ⟨m₁ + 1, by omega, fun m hm ↦ ?_⟩
    have hm2 : 2 ≤ m := by omega
    have hm1 : 1 ≤ m - 1 := by omega
    set β := (T.P (m - 1)).β
    obtain ⟨hβ0, hββ1, -, -⟩ :=
      junkRatio_eventually_aux_beta NStar Cg T hT m₁ (m - 1) hm₁ (by omega)
    have hthr := nthrReg_junk_spec Pr Cg β (T.N (m - 1)) hβ0
        ((hNreg β hβ0).trans (hT.thresholds (m - 1) hm1))
    have hb2 : 0 < β / 2 := by linarith
    have hb2m : β / 2 ≤ (T.P m).β := hhalf m hm2
    have hJ : n + Layer.kmaxβ (T.P m).β + 2 ≤ Tower.m0β (β / 2) + Layer.kmaxβ (β / 2) + 2 := by
      have h1 : n ≤ Tower.m0β (β / 2) :=
        hn.trans (junkRatio_eventually_aux_m0_mono hb2 (by linarith))
      have h2 := junkRatio_eventually_aux_kmax_mono hb2 hb2m
      omega
    refine (hcmp m hm2 (β / 2) hb2 hb2m _ hJ).trans ?_
    have hml : (m : ℝ) - 1 ≤ Real.log (T.N (m - 1)) := by
      have := hm_le_log (m - 1) hm1; push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this; exact this
    exact (mul_le_mul_of_nonneg_right hml (hGnn _ _ (hlog0 _) _)).trans hthr
  · push Not at hA
    set b₀ : ℝ := 1 / (4 * ((n : ℝ) + 11)) with hb₀
    have hb₀pos : 0 < b₀ := by rw [hb₀]; positivity
    have hb₀le : ∀ m, 1 ≤ m → b₀ ≤ (T.P m).β := fun m hm ↦
      (junkRatio_eventually_aux_m0_lt
        (junkRatio_eventually_aux_beta NStar Cg T hT m m hm le_rfl).1 (hA m hm)).le
    obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = n + Layer.kmaxβ b₀ + 2 := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ := junkRatio_eventually_aux_growth
      ((Layer.halvingChain b₀) ×ˢ (Finset.range J)) (fun q ↦ Layer.CfAt Pr Cg q.1 q.2)
    obtain ⟨m₂, hm₂2, hm₂X⟩ : ∃ m₂ : ℕ, 2 ≤ m₂ ∧ X ≤ Real.log (T.N (m₂ - 1)) := by
      obtain ⟨k, hk⟩ := exists_nat_gt X
      refine ⟨k + 2, by omega, ?_⟩
      have := hm_le_log (k + 1) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega]
      push_cast at this ⊢; linarith
    refine ⟨m₂, hm₂2, fun m hm ↦ ?_⟩
    have hm2 : 2 ≤ m := hm₂2.trans hm
    have hm1 : 1 ≤ m - 1 := by omega
    set x := Real.log (T.N (m - 1)) with hx
    have hxX : X ≤ x := hm₂X.trans (hlogmono (m₂ - 1) (m - 1) (by omega) (by omega))
    have hJm : n + Layer.kmaxβ (T.P m).β + 2 ≤ J := by
      have := junkRatio_eventually_aux_kmax_mono hb₀pos (hb₀le m (by omega)); omega
    refine (hcmp m hm2 b₀ hb₀pos (hb₀le m (by omega)) J hJm).trans ?_
    have hml : (m : ℝ) - 1 ≤ x := by
      have := hm_le_log (m - 1) hm1; push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this; exact this
    have hprod : ∑ b' ∈ Layer.halvingChain b₀, ∑ j ∈ Finset.range J,
        Layer.CfAt Pr Cg b' j * x ^ Layer.CfAt Pr Cg b' j =
        ∑ q ∈ (Layer.halvingChain b₀) ×ˢ (Finset.range J),
          Layer.CfAt Pr Cg q.1 q.2 * x ^ Layer.CfAt Pr Cg q.1 q.2 := by
      rw [Finset.sum_product]
    have hNx : T.N (m - 1) ^ (1 / 5 : ℝ) = Real.exp (x / 5) := by
      rw [hx, Real.rpow_def_of_pos (by linarith [hN1 (m - 1)])]; congr 1; ring
    rw [hNx]
    calc ((m : ℝ) - 1) * ∑ b' ∈ Layer.halvingChain b₀, ∑ j ∈ Finset.range J,
          Layer.CfAt Pr Cg b' j * x ^ Layer.CfAt Pr Cg b' j
        ≤ x * ∑ b' ∈ Layer.halvingChain b₀, ∑ j ∈ Finset.range J,
          Layer.CfAt Pr Cg b' j * x ^ Layer.CfAt Pr Cg b' j :=
          mul_le_mul_of_nonneg_right hml (hGnn _ _ (hlog0 _) _)
      _ = x * ∑ q ∈ (Layer.halvingChain b₀) ×ˢ (Finset.range J),
          Layer.CfAt Pr Cg q.1 q.2 * x ^ Layer.CfAt Pr Cg q.1 q.2 := by
          nlinarith
      _ ≤ Real.exp (x / 5) := hX x hxX

/-- The junk ratio is nonnegative. -/
theorem junkRatio_nonneg (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (n m : ℕ) :
    0 ≤ JunkRatio Cg T n m := by
  obtain ⟨-, -, hN, -⟩ := junkRatio_eventually_aux_ladder NStar Cg T hT
  unfold JunkRatio
  apply div_nonneg
  · refine Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have hc : 0 ≤ Cf T Cg l j :=
      (Classical.choose_spec (Layer.nthrRates_spec Pr (T.P l).β (Cg (T.P l).β))).1 j
    exact mul_nonneg hc (Real.rpow_nonneg (Real.log_nonneg (hN l)) _)
  · exact Real.rpow_nonneg (by linarith [hN (m - 1)]) _

/-- The size facts of a parked layer on a later stage: gradient size within `[Aflat / 2, 8 Aflat]`,
`ν |Theta| ≤ 8 sqrt 2 sqrt κ Aflat`, and the frequency gauge. -/
theorem fan_err_rows_aux_dict (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (k : ℕ) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) (u : ℝ) (hu : u ∈ T.I k) :
    0 < T.Aflat m ∧ T.Agrad m u ≤ 8 * T.Aflat m ∧ T.Aflat m / 2 ≤ T.Agrad m u ∧ 1 ≤ T.Aflat4 m ∧
      T.nu m * |T.Theta m u| ≤ 8 * Real.sqrt 2 * Real.sqrt κ * T.Aflat m ∧
      1 ≤ T.N (m - 1) ∧ T.N (m - 1) ≤ Real.log (T.N m) ^ Cg (T.P m).β ∧ Real.exp 1 ≤ T.N m := by
  have hk : 1 ≤ k := by omega
  obtain ⟨hκ, -⟩ := hT.klog
  obtain ⟨hIL, -, ⟨R, hK, -, K, hS4, hG, -⟩, -⟩ := hT.older k hk u hu m hm1 hmk
  have hSRk : T.StateRed k := (hT.state k hk).1
  have htm : T.t m ≤ u := by
    have h1 : T.t m ≤ T.t k := by
      rcases eq_or_lt_of_le hmk with h | h
      · rw [h]
      · exact (hSRk.t_mono (Set.mem_ofPred.mpr hmk) (Set.mem_ofPred.mpr (le_refl k)) h).le
    exact h1.trans hu.1
  have htIn : T.tIn m ≤ u := by
    have h0 : T.tIn m ≤ T.t m := by
      change T.t (m - 1) ≤ T.t m
      have hmm := hSRk.man_mem m hm1 hmk
      exact (hmm.1.trans hmm.2).le
    exact h0.trans htm
  obtain ⟨hAlo, hAhi⟩ := hIL.A_window u ⟨htIn, le_rfl⟩ htm
  have hAflat : 0 < T.Aflat m := by
    have hSRm : T.StateRed m := (hT.state m hm1).1
    exact hSRm.Aflat_pos m le_rfl
  have hNm : T.N m = (T.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hNe : Real.exp 1 ≤ T.N m := by rw [hNm]; exact hG.N_ge
  have hNpos : 0 < T.N m := (Real.exp_pos 1).trans_le hNe
  have hAf : (T.bg m u).Aflat = T.Aflat4 m := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left htIn]
  have hAf4 : 1 ≤ T.Aflat4 m := by rw [← hAf]; exact hG.Aflat.1
  have hxi : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.xiN m u‖ := by
    have h : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Layer.xiN R.Xt u‖ := (hS4.stretch u ⟨htIn, le_rfl⟩).1
    rwa [← TowerEstimates.TowerData.xiN_eq_recipe T m hm1 u R hK u ⟨htIn, le_rfl⟩] at h
  have h2inv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by cas
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hxipos : 0 < ‖T.xiN m u‖ := lt_of_lt_of_le (by rw [h2inv]; positivity) hxi
  have hxiinv : ‖T.xiN m u‖⁻¹ ≤ Real.sqrt 2 := by
    rw [h2inv] at hxi
    have := inv_anti₀ (by positivity) hxi
    rwa [inv_inv] at this
  have hAgrad : T.Agrad m u = |T.Theta m u| * (T.N m * ‖T.xiN m u‖) := by
    unfold TowerData.Agrad TowerData.xi; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  have hNT : T.N m * |T.Theta m u| = T.Agrad m u * ‖T.xiN m u‖⁻¹ := by grind
  have hν : T.nu m * |T.Theta m u| =
      Real.sqrt (κ / T.Aflat4 m) * (T.Agrad m u * ‖T.xiN m u‖⁻¹) := by
    unfold TowerData.nu; rw [← hNT]; ring
  have hsq : Real.sqrt (κ / T.Aflat4 m) ≤ Real.sqrt κ := by
    apply Real.sqrt_le_sqrt
    exact div_le_self hκ.le hAf4
  refine ⟨hAflat, hAhi, hAlo, hAf4, ?_, hG.Nprev.1, ?_, hNe⟩
  · rw [hν]
    have hA0 : 0 ≤ T.Agrad m u := by unfold TowerData.Agrad; positivity
    calc Real.sqrt (κ / T.Aflat4 m) * (T.Agrad m u * ‖T.xiN m u‖⁻¹)
        ≤ Real.sqrt κ * (8 * T.Aflat m * Real.sqrt 2) :=
          mul_le_mul hsq (mul_le_mul hAhi hxiinv (by positivity) (by positivity)) (by positivity)
            (Real.sqrt_nonneg _)
      _ = 8 * Real.sqrt 2 * Real.sqrt κ * T.Aflat m := by ring
  · have h := hG.Nprev.2
    unfold LayerParams.gauge at h
    rwa [← hNm] at h

/-- Finitely many monotone properties with witnesses have a common witness. -/
theorem timeReg_bgTimeData_aux_unif (N : ℕ) (Q : ℕ → ℝ → Prop)
    (hmono : ∀ j C C', C ≤ C' → Q j C → Q j C')
    (h : ∀ j ≤ N, ∃ C : ℝ, 0 ≤ C ∧ Q j C) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ N, Q j C := by
  induction N with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := h 0 le_rfl
    exact ⟨C, hC0, fun j hj ↦ by rw [Nat.le_zero.1 hj]; exact hC⟩
  | succ N ih =>
    obtain ⟨C, hC0, hC⟩ := ih (fun j hj ↦ h j (by omega))
    obtain ⟨C', _, hC'⟩ := h (N + 1) le_rfl
    refine ⟨max C C', le_max_of_le_left hC0, fun j hj ↦ ?_⟩
    rcases Nat.lt_or_ge j (N + 1) with hlt | hge
    · exact hmono j C _ (le_max_left _ _) (hC j (by omega))
    · have : j = N + 1 := le_antisymm hj hge
      rw [this]; exact hmono _ C' _ (le_max_right _ _) hC'

/-- Iterated derivatives within an interior interval agree with those within `[0, ∞)`. -/
private theorem timeReg_bgTimeData_aux_set (f : ℝ → ℝ) (T₂ a b t : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b < T₂)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T₂)) (ht : t ∈ Icc a b) (i : ℕ) :
    iteratedDerivWithin i f (Icc a b) t = iteratedDerivWithin i f (Ici 0) t := by
  have h1 : iteratedDerivWithin i f (Icc a b) t = iteratedDerivWithin i f (Icc 0 T₂) t := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_subset (Icc_subset_Icc ha hb.le) (uniqueDiffOn_Icc hab)
      (uniqueDiffOn_Icc (by linarith)) (hf.of_le (by exact_mod_cast le_top)) ht]
  have h2 : iteratedDerivWithin i f (Icc 0 T₂) t = iteratedDerivWithin i f (Ici 0) t := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_congr_set]
    have hnb : Iio T₂ ∈ 𝓝 t := Iio_mem_nhds (lt_of_le_of_lt ht.2 hb)
    filter_upwards [hnb] with s hs
    apply propext
    show s ∈ Icc 0 T₂ ↔ s ∈ Ici 0
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_of_lt hs⟩⟩
  rw [h1, h2]

/-- Time derivatives of a jointly smooth field are smooth in space. -/
private theorem timeReg_bgTimeData_aux_xslice (a b : ℝ) (hab : a < b) (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ)) (i : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (fun x : R2 ↦ iteratedDerivWithin i (fun s ↦ F (s, x)) (Icc a b) t) := by
  have h := Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab F hF i
  have hmap : ContDiff ℝ ∞ (fun x : R2 ↦ ((t, x) : ℝ × R2)) := contDiff_const.prodMk contDiff_id
  have h2 := h.comp_contDiff hmap (fun x ↦ ⟨ht, mem_univ _⟩)
  exact h2

/-- The Biot–Savart velocity of a compactly supported smooth vorticity has `C^k` norm at most
`(7/2)(1 + ρ)` times the `C^(k+1)` norm of the vorticity. -/
private theorem timeReg_bgTimeData_aux_A2i_bs (ρ : ℝ) (hρ : 0 ≤ ρ)
    (k : ℕ) (ζ : R2 → ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hsupp : tsupport ζ ⊆ Metric.closedBall (0 : R2) ρ)
    (M : ℝ) (hM : 0 ≤ M) (hcn : Analysis.cnorm (k + 1) ζ ≤ ENNReal.ofReal M) (i : Fin 2) :
    Analysis.cnorm k (fun x ↦ biotSavart ζ x i) ≤ ENNReal.ofReal (7 / 2 * (1 + ρ) * M) := by
  have hP := Lit.potential_theory_R2
  have hR : (0 : ℝ) < 1 + ρ := by linarith
  have hsupp' : tsupport ζ ⊆ Metric.ball (0 : R2) (1 + ρ) :=
    hsupp.trans (Metric.closedBall_subset_ball (by linarith))
  have hc : HasCompactSupport ζ :=
    (isCompact_closedBall (0 : R2) ρ).of_isClosed_subset (isClosed_tsupport ζ) hsupp
  rw [Kit.biotSavart_cnorm_global_aux_repr hP ζ hζ hc i]
  apply Analysis.cnorm_le_of_forall_le
  intro w hw x
  rw [Kit.biotSavart_cnorm_global_aux_deriv i ζ hζ hc w]
  have hg : ∀ y, |iteratedPartialDeriv w ζ y| ≤ M := fun y ↦
    Analysis.abs_iterPartial_le_of_cnorm_le hM hcn w (by omega) y
  have hgs : tsupport (iteratedPartialDeriv w ζ) ⊆ Metric.ball 0 (1 + ρ) :=
    (tsupport_iteratedPartialDeriv_subset w _).trans hsupp'
  have hb := Kit.biotSavart_cnorm_global_aux_bound (1 + ρ) hR i _ hgs M hM hg x
  have hvol : (volume (Metric.ball (0 : R2) (1 + ρ))).toReal = (1 + ρ) ^ 2 * π := by
    rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR.le,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hvol] at hb
  have he : (2 * π)⁻¹ * (6 * π * (1 + ρ) + (1 + ρ)⁻¹ * ((1 + ρ) ^ 2 * π)) * M =
      7 / 2 * (1 + ρ) * M := by
    cas
  rw [he] at hb
  exact hb

/-- The same bound for the time derivatives of the velocity. -/
private theorem timeReg_bgTimeData_aux_A2i_dt {a b : ℝ} (hab : a < b)
    (om : ℝ → R2 → ℝ)
    (u : ℝ → R2 → R2) (hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ))
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hsupp : ∀ s ∈ Icc a b, tsupport (om s) ⊆ Metric.closedBall (0 : R2) ρ)
    (hu : ∀ s ∈ Icc a b, ∀ x, u s x = biotSavart (om s) x)
    (n k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) (M : ℝ) (hM : 0 ≤ M)
    (hcn : Analysis.cnorm (k + 1) (fun y ↦ iteratedDerivWithin n (fun s' ↦ om s' y) (Icc a b) s) ≤
      ENNReal.ofReal M)
    (i : Fin 2) :
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ u s' x i) (Icc a b) s) ≤
      ENNReal.ofReal (7 / 2 * (1 + ρ) * M) := by
  have hζ : ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin n (fun s' ↦ om s' y) (Icc a b) s) :=
    timeReg_bgTimeData_aux_xslice a b hab (fun z ↦ om z.1 z.2) hom n s hs
  have hζs : tsupport (fun y ↦ iteratedDerivWithin n (fun s' ↦ om s' y) (Icc a b) s) ⊆
      Metric.closedBall (0 : R2) ρ := by
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    by_contra hyρ
    apply hy
    change iteratedDerivWithin n (fun s' ↦ om s' y) (Icc a b) s = 0
    rw [iteratedDerivWithin_congr (f := fun s' ↦ om s' y) (g := fun _ ↦ (0 : ℝ))
      (fun s' hs' ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hyρ (hsupp s' hs' h))) hs,
        iteratedDerivWithin_const]
    simp
  have hcomm := (Layer.biotSavart_iteratedDerivWithin_comm hab om hom ρ hsupp n).2 s hs
  have heq : (fun x ↦ iteratedDerivWithin n (fun s' ↦ u s' x i) (Icc a b) s) =
      fun x ↦ biotSavart (fun y ↦ iteratedDerivWithin n (fun s' ↦ om s' y) (Icc a b) s) x i := by
    funext x
    rw [← hcomm x i]
    exact iteratedDerivWithin_congr (f := fun s' ↦ u s' x i) (fun s' hs' ↦ by
      simp only [hu s' hs' x]) hs
  rw [heq]
  exact timeReg_bgTimeData_aux_A2i_bs ρ hρ k _ hζ hζs M hM hcn i

/-- A uniform Biot–Savart constant at most `100` for the time derivatives of switched fields. -/
theorem timeReg_bgTimeData_aux_A2i :
    ∃ Cbs : ℝ, 0 ≤ Cbs ∧ Cbs ≤ 100 ∧ ∀ (F : ℝ → R2 → ℝ) (T₂ ρ : ℝ), 1 ≤ ρ →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Iic T₂ ×ˢ univ) →
      (∀ τ, τ ≤ T₂ → ∀ x : R2, ρ < ‖x‖ → F τ x = 0) →
      ∀ (i k : ℕ) (t : ℝ), t ∈ Ico 0 T₂ → ∀ (M : ℝ), 0 ≤ M →
        Analysis.cnorm (k + 1) (Designed.dtj i F t) ≤ ENNReal.ofReal M →
        ∀ c : Fin 2, Analysis.cnorm k (Designed.dtj i (fun τ y ↦ biotSavart (F τ) y c) t) ≤
          ENNReal.ofReal (Cbs * ρ * M) := by
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  intro F T₂ ρ hρ hF hF0 i k t ht M hM hcn c
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (t + T₂) / 2 := ⟨_, rfl⟩
  have htb : t < b := by rw [hb]; linarith [ht.2]
  have hbT : b < T₂ := by rw [hb]; linarith [ht.2]
  have h0b : (0 : ℝ) < b := lt_of_le_of_lt ht.1 htb
  have htI : t ∈ Icc 0 b := ⟨ht.1, htb.le⟩
  have hdtj : ∀ G : ℝ → R2 → ℝ, Designed.dtj i G t = fun x ↦
      iteratedDerivWithin i (fun s' ↦ G s' x) (Icc 0 b) t := by
    intro G; funext x; unfold Designed.dtj
    exact (Analysis.iteratedDerivWithin_Icc_eq_Ici (fun s' ↦ G s' x) b t htb i).symm
  rw [hdtj] at hcn ⊢
  have hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 b ×ˢ univ) :=
    hF.mono (prod_mono (fun s hs ↦ (hs.2.trans hbT.le : s ≤ T₂)) le_rfl)
  have hρ0 : 0 ≤ ρ := by linarith
  have hsupp : ∀ s ∈ Icc 0 b, tsupport (F s) ⊆ Metric.closedBall (0 : R2) ρ := by
    intro s hs
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    exact hy (hF0 s (hs.2.trans hbT.le) y h)
  have h := timeReg_bgTimeData_aux_A2i_dt h0b F (fun τ y ↦ biotSavart (F τ) y) hom ρ hρ0 hsupp
    (fun s _ x ↦ rfl) i k t htI M hM hcn c
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_nonneg hM (by linarith : (0 : ℝ) ≤ ρ - 1)]

/-- Derivatives within an interval of a function equal to a smooth one agree with the derivatives
within `[0, ∞)` of the latter. -/
theorem timeReg_bgTimeData_aux_A2ii_transfer (f g : ℝ → ℝ) (T₂ a b t : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b < T₂)
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T₂)) (hfg : EqOn f g (Icc a b)) (ht : t ∈ Icc a b) (i : ℕ) :
    iteratedDerivWithin i f (Icc a b) t = iteratedDerivWithin i g (Ici 0) t := by
  rw [iteratedDerivWithin_congr hfg ht]
  exact timeReg_bgTimeData_aux_set g T₂ a b t ha hab hb hg ht i

/-- A jointly smooth field is smooth in time at each point. -/
private theorem timeReg_bgTimeData_aux_A2ii_slice (F : ℝ × R2 → ℝ) (τ T₂ : ℝ) (hT : T₂ ≤ τ)
    (hF : ContDiffOn ℝ ∞ F (Iic τ ×ˢ univ)) (x : R2) :
    ContDiffOn ℝ ∞ (fun s ↦ F (s, x)) (Icc 0 T₂) :=
  hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨(hs.2.trans hT : s ≤ τ), mem_univ _⟩)

/-- The time derivatives of a layer on an interval are those of the switched layer. -/
theorem timeReg_bgTimeData_aux_A2ii_cut (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (l : ℕ) (hl : 1 ≤ l) (k₂ : ℕ)
    (hk₂ : 2 ≤ k₂) (hlk : l ≤ k₂)
    (a b : ℝ) (ha0 : 0 ≤ a) (hla : T.tIn l ≤ a) (hab : a < b) (hb : b < T.t k₂) (t : ℝ)
    (ht : t ∈ Icc a b) (x : R2) (i : ℕ) :
    iteratedDerivWithin i (fun s ↦ T.θL l s x) (Icc a b) t =
      Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t x ∧
    iteratedDerivWithin i (fun s ↦ T.omL l s x) (Icc a b) t =
      Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.omL l τ y else 0) t x ∧
    ∀ c : Fin 2, iteratedDerivWithin i (fun s ↦ T.uL l s x c) (Icc a b) t =
      Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t x := by
  obtain ⟨hθ, hω, hu⟩ := bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT l hl k₂ hk₂ hlk
  have hT₂ : b < (b + T.t k₂) / 2 := by linarith
  have hT₂' : (b + T.t k₂) / 2 ≤ T.t k₂ := by linarith
  have hin : ∀ s ∈ Icc a b, T.tIn l ≤ s := fun s hs ↦ hla.trans hs.1
  unfold Designed.dtj
  refine ⟨?_, ?_, fun c ↦ ?_⟩
  · refine timeReg_bgTimeData_aux_A2ii_transfer _ _ ((b + T.t k₂) / 2) a b t ha0 hab hT₂
      (timeReg_bgTimeData_aux_A2ii_slice _ _ _ hT₂' hθ x) (fun s hs ↦ ?_) ht i
    change T.θL l s x = (if T.tIn l ≤ s then T.θL l s x else 0)
    rw [ite_eq_left (hin s hs)]
  · refine timeReg_bgTimeData_aux_A2ii_transfer _ _ ((b + T.t k₂) / 2) a b t ha0 hab hT₂
      (timeReg_bgTimeData_aux_A2ii_slice _ _ _ hT₂' hω x) (fun s hs ↦ ?_) ht i
    change T.omL l s x = (if T.tIn l ≤ s then T.omL l s x else 0)
    rw [ite_eq_left (hin s hs)]
  · refine timeReg_bgTimeData_aux_A2ii_transfer _ _ ((b + T.t k₂) / 2) a b t ha0 hab hT₂
      (timeReg_bgTimeData_aux_A2ii_slice _ _ _ hT₂' (hu c) x) (fun s hs ↦ ?_) ht i
    change T.uL l s x c = (if T.tIn l ≤ s then T.uL l s x c else 0)
    rw [ite_eq_left (hin s hs)]

/-- The switched velocity of a layer is the Biot–Savart velocity of its switched vorticity, at every
order of time derivative. -/
theorem timeReg_bgTimeData_aux_A2ii_supp (Rχ : ℝ) (hRχ : 0 ≤ Rχ)
    (hχ : tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) Rχ)
    (NStar Cg : ℝ → ℝ) (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m k₁ : ℕ) (hmk : m ≤ k₁) (l : ℕ) (hl : 1 ≤ l)
    (hlm : l < m) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn l ≤ z.1 then T.omL l z.1 z.2 else 0)
      (Iic (T.t (k₁ + 2)) ×ˢ univ) ∧
      (∀ τ, τ ≤ T.t (k₁ + 2) → ∀ x : R2, Real.log (T.N l) ^ Cg (T.P l).β + Rχ < ‖x‖ →
        (if T.tIn l ≤ τ then T.omL l τ x else 0) = 0) ∧
      ∀ (i : ℕ) (t : ℝ), t ∈ Ico 0 (T.t (k₁ + 2)) → ∀ c : Fin 2,
        Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t =
          Designed.dtj i (fun τ y ↦
            biotSavart (fun y' ↦ if T.tIn l ≤ τ then T.omL l τ y' else 0) y c) t := by
  have hlk : l ≤ k₁ + 2 := by omega
  obtain ⟨-, hω, -⟩ := bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT l hl
      (k₁ + 2) (by omega) hlk
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hI : T.t (k₁ + 2) ∈ T.I (k₁ + 2) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, _, K, _, hG, -⟩, -⟩ :=
    hT.older (k₁ + 2) (by omega) (T.t (k₁ + 2)) hI l hl hlk
  obtain ⟨tv, hSO⟩ := hT.sizes (k₁ + 2) (by omega) (T.t (k₁ + 2)) hI l hl hlk R hKin
  obtain ⟨hD, hrun⟩ := hT.run (k₁ + 1) (by omega)
  have hreal : ∀ s ∈ Icc (T.tIn l) (T.t (k₁ + 2)), ∀ x,
      T.θL l s x = thetaLayer Pr (T.P l) R (T.N (l - 1)) s x ∧
      T.omL l s x = omegaLayer Pr (T.P l) R (T.N (l - 1)) s x ∧
      T.uL l s x = uLayer Pr (T.P l) R (T.N (l - 1)) s x :=
    hrun.realised l hl (by omega) R hKin
  have hl0 : l ≠ 0 := by omega
  have hN : T.N l = (T.P l).N := by unfold TowerData.N; rw [ite_eq_right hl0]
  have hNe : Real.exp 1 ≤ (T.P l).N := hG.N_ge
  have hN1 : 1 ≤ (T.P l).N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlog0 : 0 ≤ Real.log (T.N l) ^ Cg (T.P l).β := by
    rw [hN]; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hgauge : (T.P l).gammaStar * (T.P l).ell ≤ Real.log (T.N l) ^ Cg (T.P l).β := by
    have hg : (T.P l).gammaStar ≤ (T.P l).gauge (Cg (T.P l).β) := hG.gammaStar
    unfold LayerParams.gauge at hg
    rw [hN]
    have hell1 : (T.P l).ell ≤ 1 := by
      unfold LayerParams.ell
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [(T.P l).β_pos])
    have hell0 : 0 ≤ (T.P l).ell := by
      unfold LayerParams.ell; exact Real.rpow_nonneg (by linarith) _
    rcases le_or_gt 0 (T.P l).gammaStar with h0 | h0
    · exact (mul_le_mul_of_nonneg_left hell1 h0).trans (by rw [mul_one]; exact hg)
    · rw [hN] at hlog0
      exact (mul_nonpos_of_nonpos_of_nonneg h0.le hell0).trans hlog0
  refine ⟨hω, fun τ hτ x hx ↦ ?_, fun i t ht c ↦ ?_⟩
  · by_cases hin : T.tIn l ≤ τ
    · rw [ite_eq_left hin, (hreal τ ⟨hin, hτ⟩ x).2.1]
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      rcases hSO.supp_om τ ⟨hin, hτ⟩ hmem with h1 | h1
      · have := mem_closedBall_zero_iff.1 h1
        linarith
      · have := mem_closedBall_zero_iff.1 (hχ h1)
        linarith [hlog0]
    · rw [ite_eq_right hin]
  · obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (t + T.t (k₁ + 2)) / 2 := ⟨_, rfl⟩
    have htb : t < b := by rw [hb]; linarith [ht.2]
    have hbT : b < T.t (k₁ + 2) := by rw [hb]; linarith [ht.2]
    funext x
    unfold Designed.dtj
    rw [← Analysis.iteratedDerivWithin_Icc_eq_Ici _ b t htb i,
        ← Analysis.iteratedDerivWithin_Icc_eq_Ici _ b t htb i]
    refine iteratedDerivWithin_congr (fun s hs ↦ ?_) (show t ∈ Icc 0 b from ⟨ht.1, htb.le⟩)
    change (if T.tIn l ≤ s then T.uL l s x c else 0) =
      biotSavart (fun y' ↦ if T.tIn l ≤ s then T.omL l s y' else 0) x c
    by_cases hin : T.tIn l ≤ s
    · have hsI : s ∈ Icc (T.tIn l) (T.t (k₁ + 2)) := ⟨hin, hs.2.trans hbT.le⟩
      have hω' : (fun y' ↦ T.omL l s y') = omegaLayer Pr (T.P l) R (T.N (l - 1)) s :=
        funext fun y' ↦ (hreal s hsI y').2.1
      simp only [ite_eq_left hin]
      rw [(hreal s hsI x).2.2, hω']
      rfl
    · simp only [ite_eq_right hin]
      rw [Layer.biotSavart_zero]
      rfl

/-- The order of the times around layer `m`'s era. -/
private theorem timeReg_bgTimeData_aux_A2ii_era (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (m k₁ : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.I k₁) :
    0 ≤ T.tIn m ∧ T.tIn m < t' ∧ t' < T.t (k₁ + 2) ∧ T.t (k₁ + 2) < T.Tstar ∧ 0 < T.t (k₁ + 2) ∧
      (∀ l, l < m → T.tIn l ≤ T.tIn m) ∧ T.tIn 0 = 0 := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have htlt := bg_coeff_smooth_aux_tlt NStar Cg T hT
  have ht0 : T.t 0 = 0 := hT.base.t_zero
  have hIn : ∀ l, T.tIn l = T.t (l - 1) := fun l ↦ rfl
  obtain ⟨-, -, hlt, -⟩ := Tstar_le NStar Cg T hT
  have h1 : T.tIn m < t' := by
    rw [hIn]; exact lt_of_lt_of_le (lt_of_lt_of_le (htlt (m - 1)) (hmono (by omega))) ht'.1
  have h2 : t' < T.t (k₁ + 2) := lt_of_le_of_lt ht'.2 (htlt (k₁ + 1))
  refine ⟨by rw [hIn, ← ht0]; exact hmono (Nat.zero_le _), h1, h2, hlt _, ?_, fun l hl ↦
      ?_, by rw [hIn, show 0 - 1 = 0 from rfl, ht0]⟩
  · have : 0 ≤ T.tIn m := by rw [hIn, ← ht0]; exact hmono (Nat.zero_le _)
    linarith
  · rw [hIn, hIn]; exact hmono (by omega)

/-- The stirrer speed is smooth and its derivatives are those of `ψ` shifted by one. -/
private theorem timeReg_bgTimeData_aux_A2ii_steer (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (a b T₂ : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < T₂) (hT₂ : T₂ < T.Tstar) (t : ℝ)
    (ht : t ∈ Icc a b) (i : ℕ) :
    ContDiffOn ℝ ∞ (deriv T.ψ) (Icc a b) ∧
      iteratedDerivWithin i (deriv T.ψ) (Icc a b) t =
        iteratedDerivWithin (i + 1) T.ψ (Ici 0) t := by
  obtain ⟨hdψ, hdeq⟩ := bg_coeff_smooth_aux_steer NStar Cg T hT T₂ (by linarith) hT₂
  have heq : EqOn (deriv T.ψ) (derivWithin T.ψ (Icc 0 T₂)) (Icc a b) :=
    fun s hs ↦ hdeq s ⟨ha.trans hs.1, lt_of_le_of_lt hs.2 hb⟩
  refine ⟨(hdψ.mono (Icc_subset_Icc ha hb.le)).congr heq, ?_⟩
  rw [iteratedDerivWithin_congr heq ht, timeReg_bgTimeData_aux_set _ T₂ a b t ha hab hb hdψ ht i,
      iteratedDerivWithin_succ']
  have htT : t < T₂ := lt_of_le_of_lt ht.2 hb
  have hgerm : ∀ s, s < T₂ → derivWithin T.ψ (Icc 0 T₂) s = derivWithin T.ψ (Ici 0) s := by
    intro s hs
    apply derivWithin_congr_set
    filter_upwards [Iio_mem_nhds hs] with u hu
    apply propext
    show u ∈ Icc 0 T₂ ↔ u ∈ Ici 0
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_of_lt hu⟩⟩
  refine Filter.EventuallyEq.iteratedDerivWithin_eq ?_ (hgerm t htT)
  have hmem : Iio T₂ ∈ 𝓝[Ici (0 : ℝ)] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)
  filter_upwards [hmem] with s hs
  exact hgerm s hs

/-- The switched older layers are jointly smooth up to `t (k₁ + 2)`. -/
private theorem timeReg_bgTimeData_aux_A2ii_layer (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m k₁ : ℕ) (hmk : m ≤ k₁)
    (l : ℕ) (hl : l < m) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn l ≤ z.1 then T.θL l z.1 z.2 else 0)
      (Icc 0 (T.t (k₁ + 2)) ×ˢ univ) ∧
    ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn l ≤ z.1 then T.uL l z.1 z.2 c else 0)
      (Icc 0 (T.t (k₁ + 2)) ×ˢ univ) := by
  have ht0 : T.t 0 = 0 := hT.base.t_zero
  have hIn0 : T.tIn 0 = 0 := by change T.t (0 - 1) = 0; exact ht0
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    obtain ⟨-, -, hlt, -⟩ := Tstar_le NStar Cg T hT
    have htlt := bg_coeff_smooth_aux_tlt NStar Cg T hT
    have hmono := theta_bounded_mono_aux NStar Cg T hT
    have hpos : 0 < T.t (k₁ + 2) := by
      have := htlt (k₁ + 1); have h0 : 0 ≤ T.t (k₁ + 1) := by
        rw [← ht0]; exact hmono (Nat.zero_le _)
      linarith
    obtain ⟨hθ, -, hu⟩ := bg_coeff_smooth_aux_base_jointSmooth NStar Cg T hT
        (T.t (k₁ + 2)) hpos (hlt _)
    refine ⟨hθ.congr (fun z hz ↦ ?_), fun c ↦ (hu c).congr (fun z hz ↦ ?_)⟩
    · show (if T.tIn 0 ≤ z.1 then T.θL 0 z.1 z.2 else 0) = T.θL 0 z.1 z.2
      rw [ite_eq_left (by rw [hIn0]; exact hz.1.1)]
    · show (if T.tIn 0 ≤ z.1 then T.uL 0 z.1 z.2 c else 0) = T.uL 0 z.1 z.2 c
      rw [ite_eq_left (by rw [hIn0]; exact hz.1.1)]
  · have hsub : Icc 0 (T.t (k₁ + 2)) ×ˢ (univ : Set R2) ⊆ Iic (T.t (k₁ + 2)) ×ˢ univ :=
      prod_mono (fun s hs ↦ hs.2) le_rfl
    obtain ⟨hθ, -, hu⟩ := bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT l hlpos (k₁ + 2)
        (by omega) (by omega)
    exact ⟨hθ.mono hsub, fun c ↦ (hu c).mono hsub⟩

/-- The stirrer profile `∇^⊥ H` is smooth with finite `C^k` norms at most `CHAt`. -/
private theorem timeReg_bgTimeData_aux_A2ii_pgrad (k : ℕ) (c : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ perpGrad Pr.H x c) ∧ Analysis.cnorm k (fun x ↦ perpGrad Pr.H x c) ≠ ⊤ ∧
      0 ≤ (Analysis.cnorm k (fun x ↦ perpGrad Pr.H x c)).toReal ∧
      (Analysis.cnorm k (fun x ↦ perpGrad Pr.H x c)).toReal ≤ CHAt Pr k := by
  have hH := Pr.hH.smooth
  have hpd : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j Pr.H) := fun j ↦
    (contDiff_infty_iff_fderiv.1 hH).2.clm_apply contDiff_const
  have hpg : ContDiff ℝ ∞ (perpGrad Pr.H) := by
    unfold perpGrad
    exact ((hpd 1).neg.smul contDiff_const).add ((hpd 0).smul contDiff_const)
  have hsm : ContDiff ℝ ∞ (fun x ↦ perpGrad Pr.H x c) := contDiff_euclidean.1 hpg c
  have hsupp : tsupport (fun x ↦ perpGrad Pr.H x c) ⊆ tsupport Pr.H := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
    by_contra h
    apply hx
    have h0 : fderiv ℝ Pr.H x = 0 := fderiv_of_notMem_tsupport ℝ h
    change perpGrad Pr.H x c = 0
    have : perpGrad Pr.H x = 0 := by unfold perpGrad pd; rw [h0]; simp
    rw [this]; rfl
  have hc : HasCompactSupport (fun x ↦ perpGrad Pr.H x c) :=
    (Pr.hH.compact : IsCompact (tsupport Pr.H)).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hfin : Analysis.cnorm k (fun x ↦ perpGrad Pr.H x c) ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hsm.of_le (by exact_mod_cast le_top)) hc).ne
  refine ⟨hsm, hfin, ENNReal.toReal_nonneg, ?_⟩
  unfold CHAt
  exact Finset.single_le_sum (f := fun c' ↦ (Analysis.cnorm k (fun x ↦ perpGrad Pr.H x c')).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ c)

/-- The iterated derivative of a finite sum is the sum. -/
theorem timeReg_bgTimeData_aux_A2ii_dsum {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {ι : Type*} (u : Finset ι)
    (f : ι → ℝ → F') {S : Set ℝ} {t : ℝ} (hS : UniqueDiffOn ℝ S) (ht : t ∈ S) {n : ℕ}
    (h : ∀ j ∈ u, ContDiffWithinAt ℝ n (f j) S t) :
    iteratedDerivWithin n (fun s ↦ ∑ j ∈ u, f j s) S t = ∑ j ∈ u,
      iteratedDerivWithin n (f j) S t := by
  unfold iteratedDerivWithin
  rw [show (fun s ↦ ∑ j ∈ u, f j s) = ∑ j ∈ u, f j from (Finset.sum_fn u f).symm,
    iteratedFDerivWithin_sum_apply hS ht h, sum_apply]

/-- Derivatives of a function equal to a jointly smooth field are the field's time derivatives,
which are smooth in space. -/
theorem timeReg_bgTimeData_aux_A2ii_pack (F G : ℝ → R2 → ℝ) (T₂ a b : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b < T₂)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ))
    (hGF : ∀ s ∈ Icc a b, ∀ x, G s x = F s x) (i : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    (∀ x, ContDiffOn ℝ ∞ (fun s ↦ G s x) (Icc a b)) ∧
    (∀ x, iteratedDerivWithin i (fun s ↦ G s x) (Icc a b) t = Designed.dtj i F t x) ∧
    ContDiff ℝ ∞ (Designed.dtj i F t) := by
  have hT₂ : 0 < T₂ := by linarith
  have hslice : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc 0 T₂) := fun x ↦
    hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have htT : t < T₂ := lt_of_le_of_lt ht.2 hb
  refine ⟨fun x ↦ ((hslice x).mono (Icc_subset_Icc ha hb.le)).congr (fun s hs ↦ hGF s hs x),
      fun x ↦ ?_, ?_⟩
  · unfold Designed.dtj
    exact timeReg_bgTimeData_aux_A2ii_transfer _ _ T₂ a b t ha hab hb (hslice x)
        (fun s hs ↦ hGF s hs x) ht i
  · have h := timeReg_bgTimeData_aux_xslice 0 T₂ hT₂ (fun z ↦ F z.1 z.2) hF i t
        ⟨ha.trans ht.1, htT.le⟩
    have he : Designed.dtj i F t = fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 T₂) t := by
      funext x; unfold Designed.dtj;
          exact (Analysis.iteratedDerivWithin_Icc_eq_Ici _ T₂ t htT i).symm
    rw [he]; exact h

/-- The background velocity and temperature of layer `m` split into the stirrer and the older
layers, so their time derivatives are bounded by the sums of the older layers' bounds. -/
theorem timeReg_bgTimeData_aux_A2ii_split (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m k₁ : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k₁) (t' : ℝ)
    (ht' : t' ∈ T.I k₁)
    (i k : ℕ) (t : ℝ) (ht : t ∈ Icc (T.tIn m) t') (BU BT : ℕ → ℝ)
    (hB : ∀ l, l < m → 0 ≤ BU l ∧ 0 ≤ BT l)
    (hU : ∀ l, l < m → ∀ c : Fin 2,
      Analysis.cnorm k (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t) ≤
        ENNReal.ofReal (BU l))
    (hTh : ∀ l, l < m →
      Analysis.cnorm k (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t) ≤
      ENNReal.ofReal (BT l)) :
    (∀ c : Fin 2, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin i (fun s ↦ (T.bg m t').U s x c) (Icc (T.tIn m) t') t) ≤
      ENNReal.ofReal (|iteratedDerivWithin (i + 1) T.ψ (Ici 0) t| * CHAt Pr k +
        ∑ l ∈ Finset.range m, BU l)) ∧
    Analysis.cnorm k (fun x ↦
      iteratedDerivWithin i (fun s ↦ (T.bg m t').Th s x) (Icc (T.tIn m) t') t) ≤
      ENNReal.ofReal (∑ l ∈ Finset.range m, BT l) := by
  obtain ⟨ha0, hab, hbT, hT₂, _, hInle, _⟩ :=
    timeReg_bgTimeData_aux_A2ii_era NStar Cg T hT m k₁ hm hmk t' ht'
  have hU' : UniqueDiffOn ℝ (Icc (T.tIn m) t') := uniqueDiffOn_Icc hab
  have hlay := fun l (hl : l < m) ↦
      timeReg_bgTimeData_aux_A2ii_layer NStar Cg hNuni T hT m k₁ hmk l hl
  obtain ⟨hdψ, hψeq⟩ := timeReg_bgTimeData_aux_A2ii_steer NStar Cg T hT (T.tIn m) t' (T.t (k₁ + 2))
      ha0 hab hbT hT₂ t ht i
  have hψc : ContDiffWithinAt ℝ i (deriv T.ψ) (Icc (T.tIn m) t') t :=
    (hdψ.of_le (by exact_mod_cast le_top)).contDiffWithinAt ht
  have hBsum : 0 ≤ ∑ l ∈ Finset.range m, BU l := Finset.sum_nonneg fun l hl ↦
      (hB l (Finset.mem_range.1 hl)).1
  refine ⟨fun c ↦ ?_, ?_⟩
  · have hL := fun l (hl : l < m) ↦ timeReg_bgTimeData_aux_A2ii_pack
      (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) (fun s y ↦ T.uL l s y c)
        (T.t (k₁ + 2)) (T.tIn m) t'
      ha0 hab hbT ((hlay l hl).2 c) (fun s hs y ↦ by
        rw [ite_eq_left ((hInle l hl).trans hs.1)]) i t ht
    have hpt : (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.bg m t').U s x c) (Icc (T.tIn m) t') t) =
        fun x ↦ iteratedDerivWithin (i + 1) T.ψ (Ici 0) t * perpGrad Pr.H x c +
          ∑ l ∈ Finset.range m, Designed.dtj i (fun τ y ↦
            if T.tIn l ≤ τ then T.uL l τ y c else 0) t x := by
      funext x
      have hera : EqOn (fun s ↦ (T.bg m t').U s x c)
          (fun s ↦ perpGrad Pr.H x c * deriv T.ψ s + ∑ l ∈ Finset.range m, T.uL l s x c)
            (Icc (T.tIn m) t') := by
        intro s hs
        change (T.Ult m (min s t') x) c = _
        rw [min_eq_left hs.2]
        unfold TowerData.Ult TowerData.uSt
        rw [PiLp.add_apply, PiLp.smul_apply,
            BoussinesqBlowup.Evolution.Tower.tower_layers_reg_aux_sumApply,
            smul_eq_mul, mul_comm]
      have hJc : ContDiffWithinAt ℝ i (fun s ↦ perpGrad Pr.H x c * deriv T.ψ s)
          (Icc (T.tIn m) t') t :=
        contDiffWithinAt_const.mul hψc
      have hlc : ∀ l ∈ Finset.range m,
          ContDiffWithinAt ℝ i (fun s ↦ T.uL l s x c) (Icc (T.tIn m) t') t :=
        fun l hl ↦
          (((hL l (Finset.mem_range.1 hl)).1 x).of_le
            (by exact_mod_cast le_top)).contDiffWithinAt ht
      have hsumc : ContDiffWithinAt ℝ i (fun s ↦ ∑ l ∈ Finset.range m, T.uL l s x c)
          (Icc (T.tIn m) t') t :=
        ContDiffWithinAt.sum hlc
      rw [iteratedDerivWithin_congr hera ht,
        show (fun s ↦ perpGrad Pr.H x c * deriv T.ψ s + ∑ l ∈ Finset.range m, T.uL l s x c) =
          (fun s ↦ perpGrad Pr.H x c * deriv T.ψ s) + fun s ↦ ∑ l ∈ Finset.range m,
            T.uL l s x c from rfl,
        iteratedDerivWithin_add ht hU' hJc hsumc, iteratedDerivWithin_const_mul ht hU' _ hψc,
          hψeq, mul_comm,
        timeReg_bgTimeData_aux_A2ii_dsum _ _ hU' ht hlc]
      congr 1
      exact Finset.sum_congr rfl (fun l hl ↦ (hL l (Finset.mem_range.1 hl)).2.1 x)
    obtain ⟨hpgsm, hpgfin, hpg0, hpgle⟩ := timeReg_bgTimeData_aux_A2ii_pgrad (Pr := Pr) k c
    rw [hpt, ← Analysis.cnormOn_univ]
    have hJsm : ContDiffOn ℝ ∞ (fun x : R2 ↦
        iteratedDerivWithin (i + 1) T.ψ (Ici 0) t * perpGrad Pr.H x c) univ :=
      (contDiff_const.mul hpgsm).contDiffOn
    have hSsm : ContDiffOn ℝ ∞ (fun x : R2 ↦ ∑ l ∈ Finset.range m,
        Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t x) univ :=
      (ContDiff.sum fun l hl ↦ (hL l (Finset.mem_range.1 hl)).2.2).contDiffOn
    have hA : Analysis.cnormOn univ k (fun x ↦
        iteratedDerivWithin (i + 1) T.ψ (Ici 0) t * perpGrad Pr.H x c) ≤
        ENNReal.ofReal (|iteratedDerivWithin (i + 1) T.ψ (Ici 0) t| *
          (Analysis.cnorm k (fun x ↦ perpGrad Pr.H x c)).toReal) :=
      Evolution.cnormOn_const_mul_le _
        (by rw [Analysis.cnormOn_univ, ENNReal.ofReal_toReal hpgfin])
    have hS : Analysis.cnormOn univ k (fun x ↦ ∑ l ∈ Finset.range m,
        Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t x) ≤
        ENNReal.ofReal (∑ l ∈ Finset.range m, BU l) :=
      Evolution.cnormOn_sum_le isOpen_univ (Finset.range m)
        (fun l x ↦ Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t x)
        (fun l hl ↦ ((hL l (Finset.mem_range.1 hl)).2.2).contDiffOn) BU (fun l hl ↦
          (hB l (Finset.mem_range.1 hl)).1)
        (fun l hl ↦ (Analysis.cnormOn_univ _ _).le.trans (hU l (Finset.mem_range.1 hl) c))
    have h := Evolution.cnormOn_add_le isOpen_univ hJsm hSsm (by positivity) hBsum hA hS
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_left hpgle (abs_nonneg (iteratedDerivWithin (i + 1) T.ψ (Ici 0) t))
    linarith
  · have hL := fun l (hl : l < m) ↦ timeReg_bgTimeData_aux_A2ii_pack
      (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) (fun s y ↦ T.θL l s y)
        (T.t (k₁ + 2)) (T.tIn m) t'
      ha0 hab hbT (hlay l hl).1 (fun s hs y ↦ by rw [ite_eq_left ((hInle l hl).trans hs.1)]) i t ht
    have hpt : (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.bg m t').Th s x) (Icc (T.tIn m) t') t) =
        fun x ↦ ∑ l ∈ Finset.range m,
          Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t x := by
      funext x
      have hera : EqOn (fun s ↦ (T.bg m t').Th s x) (fun s ↦ ∑ l ∈ Finset.range m, T.θL l s x)
          (Icc (T.tIn m) t') := by
        intro s hs
        change T.Thlt m (min s t') x = _
        rw [min_eq_left hs.2]; rfl
      have hlc : ∀ l ∈ Finset.range m,
          ContDiffWithinAt ℝ i (fun s ↦ T.θL l s x) (Icc (T.tIn m) t') t :=
        fun l hl ↦
          (((hL l (Finset.mem_range.1 hl)).1 x).of_le
            (by exact_mod_cast le_top)).contDiffWithinAt ht
      rw [iteratedDerivWithin_congr hera ht, timeReg_bgTimeData_aux_A2ii_dsum _ _ hU' ht hlc]
      exact Finset.sum_congr rfl (fun l hl ↦ (hL l (Finset.mem_range.1 hl)).2.1 x)
    rw [hpt, ← Analysis.cnormOn_univ]
    exact Evolution.cnormOn_sum_le isOpen_univ (Finset.range m)
      (fun l x ↦ Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t x)
      (fun l hl ↦ ((hL l (Finset.mem_range.1 hl)).2.2).contDiffOn) BT (fun l hl ↦
        (hB l (Finset.mem_range.1 hl)).2)
      (fun l hl ↦ (Analysis.cnormOn_univ _ _).le.trans (hTh l (Finset.mem_range.1 hl)))

/-- A partial at the origin is at most the `C^1` norm. -/
private theorem timeReg_bgTimeData_aux_A2ii_entry (f : R2 → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : Analysis.cnorm 1 f ≤ ENNReal.ofReal M)
    (j : Fin 2) : |∂[j] f 0| ≤ M := by
  have := Analysis.abs_iterPartial_le_of_cnorm_le hM h [j] (by simp) 0
  exact this

/-- A matrix with entries at most `B` has norm at most `2 B`. -/
theorem timeReg_bgTimeData_aux_A2ii_opnorm (K : R2 →L[ℝ] R2) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j c : Fin 2, |K (e j) c| ≤ B) : ‖K‖ ≤ 2 * B := by
  refine ContinuousLinearMap.opNorm_le_bound K (by positivity) (fun v ↦ ?_)
  have hv : v = v 0 • e 0 + v 1 • e 1 := by
    ext i; fin_cases i <;> simp [e]
  have hKv : ∀ c : Fin 2, (K v) c = v 0 * K (e 0) c + v 1 * K (e 1) c := by
    intro c
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
  have hnK : ‖K v‖ ^ 2 = (K v) 0 ^ 2 + (K v) 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
  have hnv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
  have hrow : ∀ c : Fin 2, (K v) c ^ 2 ≤ ‖v‖ ^ 2 * (2 * B ^ 2) := by
    intro c
    rw [hKv c, hnv]
    have ha := h 0 c
    have hb := h 1 c
    have ha2 : K (e 0) c ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : K (e 1) c ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [sq_nonneg (v 0 * K (e 1) c - v 1 * K (e 0) c), sq_nonneg (v 0),
        sq_nonneg (v 1), ha2, hb2,
      mul_nonneg (sq_nonneg (v 0)) (sub_nonneg.2 hb2),
        mul_nonneg (sq_nonneg (v 1)) (sub_nonneg.2 ha2)]
  have hsq : ‖K v‖ ^ 2 ≤ (2 * B * ‖v‖) ^ 2 := by grind
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- The rotation by a right angle has norm at most `1`. -/
theorem timeReg_bgTimeData_aux_A2ii_Jop_norm : ‖(Tower.Jop : R2 →L[ℝ] R2)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ ?_)
  have hJ : Tower.Jop v = perp v := by
    unfold Tower.Jop
    ext j
    fin_cases j <;>
      simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        BoussinesqBlowup.inner_coord, e, (Tower.frame2D_facts_aux_perp_coord v).1,
        (Tower.frame2D_facts_aux_perp_coord v).2]
  rw [hJ, one_mul, frame2D_facts_aux_norm_perp]

/-- The time derivatives of the background gradients at the origin, bounded by the stirrer's and the
older layers' bounds. -/
theorem timeReg_bgTimeData_aux_A2ii_site (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m k₁ : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k₁) (t' : ℝ)
    (ht' : t' ∈ T.I k₁)
    (i : ℕ) (t : ℝ) (ht : t ∈ Icc (T.tIn m) t') (BU BT : ℕ → ℝ)
    (hB : ∀ l, l < m → 0 ≤ BU l ∧ 0 ≤ BT l)
    (hU : ∀ l, l < m → ∀ c : Fin 2,
      Analysis.cnorm 1 (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t) ≤
        ENNReal.ofReal (BU l))
    (hTh : ∀ l, l < m →
      Analysis.cnorm 1 (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t) ≤
      ENNReal.ofReal (BT l)) :
    ‖iteratedDerivWithin i (fun s ↦ (T.bg m t').D s) (Icc (T.tIn m) t') t‖ ≤
        |iteratedDerivWithin (i + 1) T.ψ (Ici 0) t| + 2 * ∑ l ∈ Finset.range m, BU l ∧
    ‖iteratedDerivWithin i (fun s ↦ (T.bg m t').G s) (Icc (T.tIn m) t') t‖ ≤
            2 * ∑ l ∈ Finset.range m, BT l := by
  obtain ⟨ha0, hab, hbT, hT₂, _, hInle, _⟩ :=
    timeReg_bgTimeData_aux_A2ii_era NStar Cg T hT m k₁ hm hmk t' ht'
  have hU' : UniqueDiffOn ℝ (Icc (T.tIn m) t') := uniqueDiffOn_Icc hab
  have hlay := fun l (hl : l < m) ↦
      timeReg_bgTimeData_aux_A2ii_layer NStar Cg hNuni T hT m k₁ hmk l hl
  have hBsum : 0 ≤ ∑ l ∈ Finset.range m, BU l := Finset.sum_nonneg fun l hl ↦
      (hB l (Finset.mem_range.1 hl)).1
  have hsubE : Icc (T.tIn m) t' ×ˢ (univ : Set R2) ⊆ Icc 0 (T.t (k₁ + 2)) ×ˢ univ :=
    prod_mono (Icc_subset_Icc ha0 hbT.le) le_rfl
  have hLu := fun l (hl : l < m) (c : Fin 2) ↦ timeReg_bgTimeData_aux_A2ii_pack
    (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) (fun s y ↦ T.uL l s y c)
      (T.t (k₁ + 2)) (T.tIn m) t'
    ha0 hab hbT ((hlay l hl).2 c) (fun s hs y ↦ by
      rw [ite_eq_left ((hInle l hl).trans hs.1)]) i t ht
  have hLθ := fun l (hl : l < m) ↦ timeReg_bgTimeData_aux_A2ii_pack
    (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) (fun s y ↦ T.θL l s y)
      (T.t (k₁ + 2)) (T.tIn m) t'
    ha0 hab hbT (hlay l hl).1 (fun s hs y ↦ by rw [ite_eq_left ((hInle l hl).trans hs.1)]) i t ht
  have hlayE : ∀ l, l < m →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.θL l z.1 z.2) (Icc (T.tIn m) t' ×ˢ univ) ∧
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.uL l z.1 z.2 c)
        (Icc (T.tIn m) t' ×ˢ univ) := by
    intro l hl
    have hin : ∀ z ∈ Icc (T.tIn m) t' ×ˢ (univ : Set R2), T.tIn l ≤ z.1 :=
      fun z hz ↦ (hInle l hl).trans hz.1.1
    refine ⟨((hlay l hl).1.mono hsubE).congr fun z hz ↦ ?_, fun c ↦
        (((hlay l hl).2 c).mono hsubE).congr fun z hz ↦ ?_⟩
    · simp only [ite_eq_left (hin z hz)]
    · simp only [ite_eq_left (hin z hz)]
  obtain ⟨gU, hgU⟩ : ∃ gU : ℝ → R2 → R2, gU = fun s x ↦ ∑ l ∈ Finset.range m, T.uL l s x := ⟨_, rfl⟩
  obtain ⟨gT, hgT⟩ : ∃ gT : ℝ → R2 → ℝ, gT = fun s x ↦ ∑ l ∈ Finset.range m, T.θL l s x := ⟨_, rfl⟩
  have hgUc : ∀ c : Fin 2, (fun z : ℝ × R2 ↦ gU z.1 z.2 c) = fun z ↦ ∑ l ∈ Finset.range m,
      T.uL l z.1 z.2 c := by
    intro c; funext z; rw [hgU];
        exact BoussinesqBlowup.Evolution.Tower.tower_layers_reg_aux_sumApply _ _ c
  have hgUsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gU z.1 z.2) (Icc (T.tIn m) t' ×ˢ univ) := by
    rw [contDiffOn_euclidean]
    intro c
    rw [hgUc c]
    exact ContDiffOn.sum fun l hl ↦ (hlayE l (Finset.mem_range.1 hl)).2 c
  have hgUcsm : ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gU z.1 z.2 c) (Icc (T.tIn m) t' ×ˢ univ) := fun c ↦ by
    fun_prop
  have hgTsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gT z.1 z.2) (Icc (T.tIn m) t' ×ˢ univ) := by
    rw [hgT]; exact ContDiffOn.sum fun l hl ↦ (hlayE l (Finset.mem_range.1 hl)).1
  obtain ⟨hgUd, hgUf⟩ := Kit.fderiv_slice_contDiffOn gU (T.tIn m) t' hgUsm
  obtain ⟨_, hgTf⟩ := Kit.fderiv_slice_contDiffOn gT (T.tIn m) t' hgTsm
  have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc (T.tIn m) t') :=
    contDiffOn_id.prodMk contDiffOn_const
  have hlineM : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc (T.tIn m) t')
      (Icc (T.tIn m) t' ×ˢ univ) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  have hDU : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gU s) 0) (Icc (T.tIn m) t') := hgUf.comp hline hlineM
  have hDT : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gT s) 0) (Icc (T.tIn m) t') := hgTf.comp hline hlineM
  obtain ⟨hdψ, hψeq⟩ := timeReg_bgTimeData_aux_A2ii_steer NStar Cg T hT (T.tIn m) t' (T.t (k₁ + 2))
      ha0 hab hbT hT₂ t ht i
  have hψc : ContDiffWithinAt ℝ i (deriv T.ψ) (Icc (T.tIn m) t') t :=
    (hdψ.of_le (by exact_mod_cast le_top)).contDiffWithinAt ht
  have hst : ∀ s, HasFDerivAt (T.uSt s) (deriv T.ψ s • (Tower.Jop : R2 →L[ℝ] R2)) 0 := by
    intro s
    have hev : T.uSt s =ᶠ[𝓝 0] ⇑(deriv T.ψ s • (Tower.Jop : R2 →L[ℝ] R2)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    exact ((deriv T.ψ s • (Tower.Jop : R2 →L[ℝ] R2)).hasFDerivAt).congr_of_eventuallyEq hev
  have hentU : ∀ j c : Fin 2,
      iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0 (e j) c) (Icc (T.tIn m) t') t =
        ∑ l ∈ Finset.range m, ∂[j]
          (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t) 0 := by
    intro j c
    have hcoord : ∀ s ∈ Icc (T.tIn m) t', fderiv ℝ (gU s) 0 (e j) c =
        ∂[j] (fun y ↦ gU s y c) 0 := by
      intro s hs
      have hd : DifferentiableAt ℝ (gU s) 0 := (hgUd s hs 0).differentiableAt
      have h1 : fderiv ℝ (fun y ↦ gU s y c) 0 =
          (EuclideanSpace.proj c).comp (fderiv ℝ (gU s) 0) := by
        have := ((EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp (0 : R2) hd.hasFDerivAt)
        exact this.fderiv
      change _ = fderiv ℝ (fun y ↦ gU s y c) 0 (EuclideanSpace.single j (1 : ℝ))
      rw [h1]; rfl
    rw [iteratedDerivWithin_congr (f := fun s ↦ fderiv ℝ (gU s) 0 (e j) c) hcoord ht]
    rw [Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm (T.tIn m) t' hab (fun z ↦ gU z.1 z.2 c)
        (hgUcsm c) j i t ht 0]
    have hinner : (fun y ↦ iteratedDerivWithin i (fun s ↦ gU s y c) (Icc (T.tIn m) t') t) =
        fun y ↦ ∑ l ∈ Finset.range m,
          Designed.dtj i (fun τ y' ↦ if T.tIn l ≤ τ then T.uL l τ y' c else 0) t y := by
      funext y
      have hlc : ∀ l ∈ Finset.range m,
          ContDiffWithinAt ℝ i (fun s ↦ T.uL l s y c) (Icc (T.tIn m) t') t :=
        fun l hl ↦
          (((hLu l (Finset.mem_range.1 hl) c).1 y).of_le
            (by exact_mod_cast le_top)).contDiffWithinAt ht
      have : (fun s ↦ gU s y c) = fun s ↦ ∑ l ∈ Finset.range m, T.uL l s y c := by cas
      rw [this, timeReg_bgTimeData_aux_A2ii_dsum _ _ hU' ht hlc]
      exact Finset.sum_congr rfl (fun l hl ↦ (hLu l (Finset.mem_range.1 hl) c).2.1 y)
    rw [hinner]
    have := Analysis.iterPartial_finset_sum (Finset.range m)
      (fun l ↦ Designed.dtj i (fun τ y' ↦ if T.tIn l ≤ τ then T.uL l τ y' c else 0) t)
      (fun l hl ↦ (hLu l (Finset.mem_range.1 hl) c).2.2) [j]
    exact congrFun this 0
  have hentT : ∀ j : Fin 2,
      iteratedDerivWithin i (fun s ↦ fderiv ℝ (gT s) 0 (e j)) (Icc (T.tIn m) t') t =
        ∑ l ∈ Finset.range m, ∂[j]
          (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t) 0 := by
    intro j
    rw [show (fun s ↦ fderiv ℝ (gT s) 0 (e j)) = fun s ↦ ∂[j] (fun y ↦ gT s y) 0 from rfl,
      Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm (T.tIn m) t' hab (fun z ↦ gT z.1 z.2)
        hgTsm j i t ht 0]
    have hinner : (fun y ↦ iteratedDerivWithin i (fun s ↦ gT s y) (Icc (T.tIn m) t') t) =
        fun y ↦ ∑ l ∈ Finset.range m,
          Designed.dtj i (fun τ y' ↦ if T.tIn l ≤ τ then T.θL l τ y' else 0) t y := by
      funext y
      have hlc : ∀ l ∈ Finset.range m,
          ContDiffWithinAt ℝ i (fun s ↦ T.θL l s y) (Icc (T.tIn m) t') t :=
        fun l hl ↦
          (((hLθ l (Finset.mem_range.1 hl)).1 y).of_le
            (by exact_mod_cast le_top)).contDiffWithinAt ht
      have : (fun s ↦ gT s y) = fun s ↦ ∑ l ∈ Finset.range m, T.θL l s y := by funext s; rw [hgT]
      rw [this, timeReg_bgTimeData_aux_A2ii_dsum _ _ hU' ht hlc]
      exact Finset.sum_congr rfl (fun l hl ↦ (hLθ l (Finset.mem_range.1 hl)).2.1 y)
    rw [hinner]
    have := Analysis.iterPartial_finset_sum (Finset.range m)
      (fun l ↦ Designed.dtj i (fun τ y' ↦ if T.tIn l ≤ τ then T.θL l τ y' else 0) t)
      (fun l hl ↦ (hLθ l (Finset.mem_range.1 hl)).2.2) [j]
    exact congrFun this 0
  have hbU : ∀ j c : Fin 2, |∑ l ∈ Finset.range m,
      ∂[j] (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t) 0| ≤
        ∑ l ∈ Finset.range m, BU l :=
    fun j c ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦
      timeReg_bgTimeData_aux_A2ii_entry _ _ (hB l (Finset.mem_range.1 hl)).1
        (hU l (Finset.mem_range.1 hl) c) j)
  have hbT : ∀ j : Fin 2, |∑ l ∈ Finset.range m,
      ∂[j] (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t) 0| ≤
        ∑ l ∈ Finset.range m, BT l :=
    fun j ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦
      timeReg_bgTimeData_aux_A2ii_entry _ _ (hB l (Finset.mem_range.1 hl)).2
        (hTh l (Finset.mem_range.1 hl)) j)
  refine ⟨?_, ?_⟩
  · have hform : EqOn (fun s ↦ (T.bg m t').D s)
        (fun s ↦ deriv T.ψ s • (Tower.Jop : R2 →L[ℝ] R2) + fderiv ℝ (gU s) 0)
          (Icc (T.tIn m) t') := by
      intro s hs
      have hUeq : (T.bg m t').U s = fun x ↦ T.uSt s x + gU s x := by
        funext x; simp only [TowerData.bg, TowerData.Ult, min_eq_left hs.2, hgU]
      change fderiv ℝ ((T.bg m t').U s) 0 = _
      rw [hUeq, fderiv_fun_add (hst s).differentiableAt (hgUd s hs 0).differentiableAt,
          (hst s).fderiv]
    have hDUc : ContDiffWithinAt ℝ i (fun s ↦ fderiv ℝ (gU s) 0) (Icc (T.tIn m) t') t :=
      (hDU.of_le (by exact_mod_cast le_top)).contDiffWithinAt ht
    have hJc : ContDiffWithinAt ℝ i (fun s ↦ deriv T.ψ s • (Tower.Jop : R2 →L[ℝ] R2))
        (Icc (T.tIn m) t') t :=
      hψc.smul contDiffWithinAt_const
    rw [iteratedDerivWithin_congr hform ht,
      show (fun s ↦ deriv T.ψ s • (Tower.Jop : R2 →L[ℝ] R2) + fderiv ℝ (gU s) 0) =
        (fun s ↦ deriv T.ψ s • (Tower.Jop : R2 →L[ℝ] R2)) + fun s ↦ fderiv ℝ (gU s) 0 from rfl,
      iteratedDerivWithin_add ht hU' hJc hDUc, iteratedDerivWithin_smul_const ht hU' hψc, hψeq]
    have hK : ‖iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0) (Icc (T.tIn m) t') t‖ ≤
        2 * ∑ l ∈ Finset.range m, BU l := by
      refine timeReg_bgTimeData_aux_A2ii_opnorm _ _ hBsum (fun j c ↦ ?_)
      have hL : iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0 (e j) c) (Icc (T.tIn m) t') t =
          (iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0) (Icc (T.tIn m) t') t) (e j) c :=
        Layer.timeRows_Xt_aux_clm
          ((EuclideanSpace.proj c).comp (ContinuousLinearMap.apply ℝ R2 (e j))) hDUc hU' ht
      rw [← hL, hentU j c]
      exact hbU j c
    calc ‖iteratedDerivWithin (i + 1) T.ψ (Ici 0) t • (Tower.Jop : R2 →L[ℝ] R2) +
          iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0) (Icc (T.tIn m) t') t‖
        ≤ ‖iteratedDerivWithin (i + 1) T.ψ (Ici 0) t • (Tower.Jop : R2 →L[ℝ] R2)‖ +
          ‖iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0) (Icc (T.tIn m) t') t‖ :=
            norm_add_le _ _
      _ ≤ |iteratedDerivWithin (i + 1) T.ψ (Ici 0) t| + 2 * ∑ l ∈ Finset.range m, BU l := by
          refine add_le_add ?_ hK
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left
              timeReg_bgTimeData_aux_A2ii_Jop_norm (abs_nonneg _)).trans (by rw [mul_one])
  · have hform : EqOn (fun s ↦ (T.bg m t').G s)
        (fun s ↦ fderiv ℝ (gT s) 0 (e 0) • (e 0 : R2) + fderiv ℝ (gT s) 0 (e 1) • (e 1 : R2))
          (Icc (T.tIn m) t') := by
      intro s hs
      have hTh : (T.bg m t').Th s = gT s := by
        funext x; simp only [TowerData.bg, TowerData.Thlt, min_eq_left hs.2, hgT]
      change (pd 0 ((T.bg m t').Th s) 0) • e 0 + (pd 1 ((T.bg m t').Th s) 0) • e 1 = _
      rw [hTh]; rfl
    have hDTj : ∀ j : Fin 2, ContDiffWithinAt ℝ i (fun s ↦ fderiv ℝ (gT s) 0 (e j))
        (Icc (T.tIn m) t') t := fun j ↦
      ((hDT.clm_apply contDiffOn_const).of_le (by exact_mod_cast le_top)).contDiffWithinAt ht
    have hDTe : ∀ j : Fin 2, ContDiffWithinAt ℝ i (fun s ↦ fderiv ℝ (gT s) 0 (e j) • (e j : R2))
        (Icc (T.tIn m) t') t :=
      fun j ↦ (hDTj j).smul contDiffWithinAt_const
    rw [iteratedDerivWithin_congr hform ht,
      show (fun s ↦ fderiv ℝ (gT s) 0 (e 0) • (e 0 : R2) + fderiv ℝ (gT s) 0 (e 1) • (e 1 : R2)) =
        (fun s ↦ fderiv ℝ (gT s) 0 (e 0) • (e 0 : R2)) + fun s ↦
          fderiv ℝ (gT s) 0 (e 1) • (e 1 : R2) from rfl,
      iteratedDerivWithin_add ht hU' (hDTe 0) (hDTe 1),
      iteratedDerivWithin_smul_const ht hU' (hDTj 0),
        iteratedDerivWithin_smul_const ht hU' (hDTj 1), hentT 0, hentT 1]
    refine (norm_smul_e_add_smul_e_le _ _).trans ?_
    linarith [hbT 0, hbT 1]

end SolutionConstruction
end BoussinesqBlowup
