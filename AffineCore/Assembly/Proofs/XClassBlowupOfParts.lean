/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ParamLinearOp
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Assembly.Statement.Main
import AffineCore.Interface.Statement.Threshold
import AffineCore.Interface.Construction.LargenessFacets
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import BoussinesqBlowup.Uniqueness.LipschitzSolutions
import BoussinesqBlowup.Lit.PotentialTheory
import CAS.CEGA

/-!
# The twenty parts give Theorem 1

`XClassBlowupOfPartsStatement`: the twenty parts of the proof imply `XClassBlowupStatement`
(`XClassBlowupOfPartsStatement.proof`). The proof makes its choices in a fixed order, since each
threshold may depend on everything chosen before it: the design and windows for the given `A₀` and
`χ₀`, the profile bounds, the Theorem A letters and constants `C_n`, the cap `ε₀` of Lemma S, then
`ε = min(ε₀, t1pEpsH5 W, 1/(g + 1))` with `g` the eighth power of the letter gauge, and only then
the thresholds and `N₁`. The front half (`t1p_front_v3`) produces a readout in full standing with
all the cascade inputs, and the back half (`t1p_back`) reads off the solution, its staircase and the
blowup.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Assembly

open BoussinesqBlowup Planar AffineCore.StageAnalysis Cascade Interface

namespace XClassBlowupOfPartsStatement

/-- The cascade letters of the assembly, `c_K = max(1, 2^10 C_Θ²)`. -/
def t1pCascadeLetters (W : StageWindows) : CascadeLetters := ⟨max 1 ((2 : ℝ) ^ 10 * W.CTheta ^ 2)⟩

/-- These cascade letters are valid. -/
private theorem t1p_cascadeLetters_valid (W : StageWindows) : (t1pCascadeLetters W).Valid :=
  ⟨le_max_left _ _⟩

/-- They satisfy `2^10 C_Θ² ≤ c_K`, the floor the cascade lemma asks for. -/
private theorem t1p_cascadeLetters_floor (W : StageWindows) :
    (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ (t1pCascadeLetters W).cK := le_max_right _ _

/-- The cap `log(C_Θ / ((1 + Ĉ_Ω) e^(G_hi)))` on `ε` that part H5 of Proposition 6.1 needs. -/
def t1pEpsH5 (W : StageWindows) : ℝ :=
  if 0 < 1 + W.COmHat then Real.log (W.CTheta / ((1 + W.COmHat) * Real.exp W.Ghi)) else 1

/-- For valid windows the cap `t1pEpsH5 W` is positive, by `CTheta_gt`. -/
private theorem t1p_epsH5_pos {W : StageWindows} (hW : W.Valid) : 0 < t1pEpsH5 W := by
  unfold t1pEpsH5
  split_ifs with h
  · have hlt := hW.CTheta_gt
    have hpos : 0 < (1 + W.COmHat) * Real.exp W.Ghi := mul_pos h (Real.exp_pos _)
    exact Real.log_pos ((one_lt_div hpos).2 hlt)
  · exact one_pos

/-- For `0 ≤ ε ≤ t1pEpsH5 W`, `(1 + Ĉ_Ω) e^(G_hi + ε) ≤ C_Θ`. -/
private theorem t1p_epsH5_smallness {W : StageWindows} (hW : W.Valid) {ε : ℝ} (hε : 0 ≤ ε)
    (hcap : ε ≤ t1pEpsH5 W) : (1 + W.COmHat) * Real.exp (W.Ghi + ε) ≤ W.CTheta := by
  have hlt := hW.CTheta_gt
  by_cases h : 0 < 1 + W.COmHat
  · have hcap' : ε ≤ Real.log (W.CTheta / ((1 + W.COmHat) * Real.exp W.Ghi)) := by
      unfold t1pEpsH5 at hcap
      rwa [ite_eq_left h] at hcap
    have hpos : 0 < (1 + W.COmHat) * Real.exp W.Ghi := mul_pos h (Real.exp_pos _)
    have hexp : Real.exp ε ≤ W.CTheta / ((1 + W.COmHat) * Real.exp W.Ghi) := by
      have := Real.exp_le_exp.2 hcap'
      rwa [Real.exp_log (div_pos (lt_trans hpos hlt) hpos)] at this
    rw [Real.exp_add, ← mul_assoc]
    calc (1 + W.COmHat) * Real.exp W.Ghi * Real.exp ε
        ≤ (1 + W.COmHat) * Real.exp W.Ghi * (W.CTheta / ((1 + W.COmHat) * Real.exp W.Ghi)) := by
          nlinarith
      _ = W.CTheta := by field_simp
  · have hle : (1 + W.COmHat) ≤ 0 := not_lt.1 h
    have h1 : (1 + W.COmHat) * Real.exp (W.Ghi + ε) ≤ (1 + W.COmHat) * Real.exp W.Ghi := by
      apply mul_le_mul_of_nonpos_left _ hle
      exact Real.exp_le_exp.2 (by linarith)
    exact le_trans h1 hlt.le

/-- The front half of the assembly. From Lemma S, the Theorem A letters and Theorem A, Lemma 5.9,
the threshold, the order of choice, the design and profile witnesses, the cascade lemma, Proposition
6.1, the master constant and Proposition 5.7 (ii): for every `A₀ ≥ 1` and radial cutoff `χ₀` there
are letters, `ε`, `N₁` and a readout in full standing with `P.A0 = A₀`, `P.chi0 = χ₀`, `Largeness`,
the master selection, Proposition 6.1, the cascade lemma and the existence of levels at every stage.
-/
private theorem t1p_front_v3 (hS : StageAnalysis.Statement)
    (hL : TimeRegularity.LettersForInhabited) (hA : TimeRegularity.Statement)
    (h59 : OrderChoiceStatement) (hT : ThresholdExists) (hO : OrderOfChoice)
    (hD : DesignParams.DesignForInhabited) (hH : ProfileBounds.HoldsInhabited)
    (hcl : CascadeLemmaClosed) (h61 : DeliveredHypsStatement) (hmk : MasterKIndependent)
    (h57 : LevelStructureStatement) :
    ∀ A₀ : ℝ, 1 ≤ A₀ → ∀ χ₀ : R2 → ℝ, IsRadialCutoff χ₀ →
      ∃ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
        (ε N1 : ℝ) (Lc : CascadeLetters) (Cprime cj : ℕ → ℝ) (LC : LevelTableCoeffs)
        (rfrak : ℕ → ℝ),
        let K := masterK Lc.cK (CRcOf P) (Cbar C) rfrak LC
        StdHypFull W A C P B ε N1 (kOfMaster P N1 K) (Protocol.readout W P N1 (kOfMaster P N1 K)) ∧
          P.A0 = A₀ ∧ P.chi0 = χ₀ ∧ Largeness W P ε N1 K ∧
          MasterSelected P N1 (kOfMaster P N1 K) K ∧
          DeliveredHyps W Lc C P B ε N1 (kOfMaster P N1 K)
            (Protocol.readout W P N1 (kOfMaster P N1 K))
            Cprime cj K ∧
          CascadeLemmaWith W Lc A C Cprime cj (CRcOf P) LC rfrak P B ε N1 (kOfMaster P N1 K)
            (Protocol.readout W P N1 (kOfMaster P N1 K)) ∧
          (∀ m : ℕ, 1 ≤ m → ∀ (Kf : ℝ) (Kmaster : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2)
              (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales),
              StageLevelsExist W Lc P B ε N1 (kOfMaster P N1 K)
                (Protocol.readout W P N1 (kOfMaster P N1 K)) m C Cprime cj (CRcOf P)
                  Kf Kmaster L Minv
                ah bh Sc) := by
  intro A₀ hA₀ χ₀ hχ₀
  obtain ⟨P, W, hP, hPA, hPχ, hW, hC⟩ := hD A₀ hA₀ χ₀ hχ₀
  obtain ⟨B, hB⟩ := hH P hP
  obtain ⟨A, hAv, hAo⟩ := hL W hW P
  obtain ⟨C, hCc, hC0, hCm, hAε⟩ := hA W A P B hW hAv hP hC hB
  obtain ⟨ε₀, hε₀, hε₀le, hSε⟩ := hS W hW P hP hC
  set g : ℝ := TimeRegularity.letterGauge W A P ^ 8 with hg
  set ε : ℝ := min ε₀ (min (t1pEpsH5 W) (1 / (g + 1)))
  have hεpos : 0 < ε := lt_min hε₀ (lt_min (t1p_epsH5_pos hW) (by positivity))
  have hεle₀ : ε ≤ ε₀ := min_le_left _ _
  have hεcap : ε ≤ t1pEpsH5 W := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεg : ε ≤ 1 / (g + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl := le_trans hεle₀ hε₀le
  have hε14 : ε ≤ 1 / 4 := le_trans hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hSmall : TimeRegularity.EpsSmall W A P ε := by
    refine ⟨hεpos.le, ?_⟩
    rw [← hg]
    calc ε * g ≤ 1 / (g + 1) * g := by gcongr
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have hH5 := t1p_epsH5_smallness hW hεpos.le hεcap
  have hOrd : A.Order W P ε := hAo _ hεpos.le hε14
  have hLv := t1p_cascadeLetters_valid W
  have hLf := t1p_cascadeLetters_floor W
  obtain ⟨cj, Cprime, h61'⟩ := h61 W (t1pCascadeLetters W) A C P B ε hLv hH5
  obtain ⟨LC, hLC, rfrak, hrf, Ncasc, hcl'⟩ :=
    hcl W (t1pCascadeLetters W) A C P B ε Cprime cj (CRcOf P)
  obtain ⟨N57, h57'⟩ := h57 W (t1pCascadeLetters W) A C P B ε Cprime cj (CRcOf P)
  have hK0nn : (0 : ℝ) ≤ (t1pCascadeLetters W).cK := le_trans zero_le_one hLv.one_le_cK
  have hCRc : ∀ j : ℕ, 0 ≤ CRcOf P j := fun j ↦ ENNReal.toReal_nonneg
  obtain ⟨hmono, hdom⟩ := hmk _ (CRcOf P) (Cbar C) rfrak LC hK0nn hCRc hrf hLC
  have hMD : MasterDominates (CRcOf P)
      (masterK (t1pCascadeLetters W).cK (CRcOf P) (Cbar C) rfrak LC) := ⟨hmono, hdom hLv.one_le_cK⟩
  obtain ⟨NA, hNA⟩ := hAε _ hOrd hSmall
  obtain ⟨NS, hNS⟩ := hSε _ hεpos hεle₀
  obtain ⟨NT, hNT⟩ := hT W hW P hP _ hεpos
    (masterK (t1pCascadeLetters W).cK (CRcOf P) (Cbar C) rfrak LC)
  set N1 : ℝ := max (max (max NS NA) NT) (max Ncasc N57)
  have hN1S : NS ≤ N1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hN1A : NA ≤ N1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hN1T : NT ≤ N1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN1c : Ncasc ≤ N1 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN157 : N57 ≤ N1 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlarge := hNT N1 hN1T
  have hN1gt : 1 < N1 := lt_trans (Real.one_lt_exp_iff.2 one_pos) hlarge.exp_one_lt
  have hK0 := hlarge.n8.master_zero
  obtain ⟨-, hkadm, -, hktend⟩ := h59 P N1 _ hN1gt hK0
  have hsel := (hO P _ N1 hN1gt.le hK0).2
  obtain ⟨-, hfacts⟩ := hNS N1 hN1S _ hkadm
  have hSkel : StdHypS W P B ε N1 _ (Protocol.readout W P N1 _) :=
    { valid := hW, admissible := hP, compatible := hC, holds := hB, eps_pos := hεpos,
       eps_le := hεle,
      kAdmissible := hkadm, facts := hfacts }
  have hBudg : StdHypA W A C P B ε N1 _ (Protocol.readout W P N1 _) :=
    { skel := hSkel, lettersA := hAv, orderA := hOrd, constants := ⟨hCc, hC0, hCm⟩,
      budgets := hNA N1 hN1A _ _ hSkel }
  have hStd : StdHyp W A C P B ε N1 _ (Protocol.readout W P N1 _) :=
    { budg := hBudg, nesting := hlarge.n9.nesting, kTendsto := hktend }
  have h61'' := h61' _ hMD N1 _ _ hBudg hlarge hsel
  have hcw := hcl' N1 _ _ hBudg hLv hLf hN1c
  have h57'' : ∀ m : ℕ, 1 ≤ m → ∀ (Kf : ℝ) (Km : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2)
      (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales),
      StageLevelsExist W (t1pCascadeLetters W) P B ε N1 _
        (Protocol.readout W P N1 _) m C Cprime cj
        (CRcOf P) Kf Km L Minv ah bh Sc :=
    fun m hm Kf Km L Minv ah bh Sc ↦ (h57' N1 _ _ hBudg hLv hN157 m hm Kf Km L Minv ah bh Sc).2
  exact ⟨W, A, C, P, B, ε, N1, t1pCascadeLetters W, Cprime, cj, LC, rfrak,
    { toStdHyp := hStd,
      cascadeTier := ⟨t1pCascadeLetters W, Cprime, cj, LC, rfrak, h61'', hcw, hlarge,
          hLv, hLC, hrf, hMD,
        hsel, h57''⟩ },
    hPA, hPχ, hlarge, hsel, h61'', hcw, h57''⟩

/-- On `[t_k, t_{k+1})` the stage map of a staircase is `k`. -/
private theorem t1p_staircase_stage_eq {Tst : ℝ} (St : Staircase Tst) (k : ℕ) (τ : ℝ)
    (hτ : τ ∈ Ico (St.t k) (St.t (k + 1))) : St.stage τ = k := by
  unfold Staircase.stage
  have hmono : StrictMono St.t := St.t_strictMono
  have hset : {n : ℕ | St.t n ≤ τ} = Set.Iic k := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro h
      by_contra hlt
      rw [not_le] at hlt
      have : St.t (k + 1) ≤ St.t n := hmono.monotone (Nat.succ_le_of_lt hlt)
      linarith [hτ.2]
    · intro h
      exact (hmono.monotone h).trans hτ.1
  rw [hset]
  exact csSup_Iic

/-- Eventually `m n ≤ 2^(n-1)`. -/
private theorem t1p_linear_le_two_pow (m : ℕ) : ∀ᶠ n : ℕ in atTop, m * n ≤ 2 ^ (n - 1) := by
  have h := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 / (2 * ((m : ℝ) + 1)) :=
    (h.eventually (Iic_mem_nhds (by positivity)))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hkey : 2 * ((m : ℝ) + 1) * n ≤ 2 ^ n := by
    have : (n : ℝ) * (1 / 2 : ℝ) ^ n * (2 * ((m : ℝ) + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
      rwa [one_div_mul_cancel (by positivity)] at this
    have hh : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    nlinarith [hh]
  have hnat : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by cas
  have : ((m * n : ℕ) : ℝ) ≤ ((2 ^ (n - 1) : ℕ) : ℝ) := by grind
  exact_mod_cast this

/-- For `a > 1`, eventually `q^n ≤ a^(2^(n-1))`. -/
private theorem t1p_geom_le_doubleExp {a : ℝ} (ha : 1 < a) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, q ^ n ≤ a ^ (2 ^ (n - 1)) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt |q| ha
  filter_upwards [t1p_linear_le_two_pow m] with n hn
  calc q ^ n ≤ |q| ^ n := by rw [← abs_pow]; exact le_abs_self _
    _ ≤ (a ^ m) ^ n := pow_le_pow_left₀ (abs_nonneg _) hm.le n
    _ = a ^ (m * n) := by rw [pow_mul]
    _ ≤ a ^ (2 ^ (n - 1)) := pow_le_pow_right₀ ha.le hn

/-- For `N₁ ≥ 1`, every `N_m` with `m ≥ 1` is at least `1` and at least `N₁^(2^(m-1))`. -/
private theorem t1p_N_facts (P : DesignParams) {N1 : ℝ} (hN1 : 1 ≤ N1) :
    ∀ m, 1 ≤ m → 1 ≤ N P N1 m ∧ N1 ^ (2 ^ (m - 1)) ≤ N P N1 m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [N, hN1]
  | succ n hn ih =>
      obtain ⟨ih1, ih2⟩ := ih
      match n, hn with
      | (n' + 1), _ =>
        have hQ : 2 ≤ Q P (n' + 2) := by unfold Q; omega
        have hNsq : N P N1 (n' + 1) ^ 2 ≤ N P N1 (n' + 2) := by
          change N P N1 (n' + 1) ^ 2 ≤ N P N1 (n' + 1) ^ Q P (n' + 2)
          exact pow_le_pow_right₀ ih1 hQ
        refine ⟨le_trans ih1 (le_trans (by nlinarith) hNsq), le_trans ?_ hNsq⟩
        have : N1 ^ (2 ^ (n' + 1 + 1 - 1)) = (N1 ^ (2 ^ (n' + 1 - 1))) ^ 2 := by cas
        rw [this]
        exact pow_le_pow_left₀ (by positivity) ih2 2

/-- The tower step `N_{m+1} = N_m^(Q_{m+1})` for `m ≥ 1`. -/
private theorem t1p_N_succ {P : DesignParams} {N1 : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    N P N1 (m + 1) = N P N1 m ^ Q P (m + 1) := by
  match m, hm with
  | (n + 1), _ => rfl

/-- The staircase times: `0`, then the target times `t_A(n)` of the stages. -/
def t1pStairT (S : SkeletonReadout) (n : ℕ) : ℝ := if n = 0 then 0 else S.tA n

/-- The staircase heights: `2 cos((1 + ε) s_*) A₀` at step `0`, then `2 (1 - ε²) c_A N_n^β`, twice
the gradient floors of Theorem 7.6 (b) and the initial readout. -/
def t1pStairA (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 2 * (Real.cos ((1 + ε) * P.sStar) * P.A0)
  else 2 * ((1 - ε ^ 2) * W.cA * N P N1 n ^ beta)

/-- The height at step `n + 1` is `2 (1 - ε²) c_A N_{n+1}^β`. -/
private theorem t1p_stairA_succ (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (n : ℕ) :
    t1pStairA W P ε N1 (n + 1) = 2 * ((1 - ε ^ 2) * W.cA * N P N1 (n + 1) ^ beta) := by rfl

/-- For an admissible design and `0 < ε ≤ 1/4`, `cos((1 + ε) s_*) > 0`. -/
private theorem t1p_cos_pos {P : DesignParams} (hP : P.Admissible) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    0 < Real.cos ((1 + ε) * P.sStar) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have : 0 < (1 + ε) * P.sStar := by have := hP.sStar_pos; positivity
    linarith [Real.pi_pos]
  · have h1 : (1 + ε) * P.sStar < 5 / 4 := by
      have := hP.sStar_lt_one; have := hP.sStar_pos
      nlinarith
    linarith [Real.pi_gt_three]

/-- Every staircase height is positive. -/
private theorem t1p_stairA_pos {W : StageWindows} (hW : W.Valid) {P : DesignParams}
    (hP : P.Admissible) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {N1 : ℝ} (hN1 : 1 ≤ N1) (n : ℕ) :
    0 < t1pStairA W P ε N1 n := by
  unfold t1pStairA
  split_ifs with h
  · have := t1p_cos_pos hP hε hε'; have := hP.one_le_A0; positivity
  · have hε2 : 0 < 1 - ε ^ 2 := by nlinarith
    have hN : 0 < N P N1 n := lt_of_lt_of_le one_pos (t1p_N_facts P hN1 n (by omega)).1
    have := hW.cA_pos
    positivity

/-- The staircase of the assembled solution, with times `t1pStairT` and heights `t1pStairA`. Its
heights grow superexponentially because `N_n ≥ N₁^(2^(n-1))`. -/
private def t1pStaircase {W : StageWindows} (hW : W.Valid) {P : DesignParams} (hP : P.Admissible)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {N1 : ℝ} (hN1 : 1 < N1) {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) : Staircase S.Tstar where
  t := t1pStairT S
  A := t1pStairA W P ε N1
  t_zero := by simp [t1pStairT]
  t_strictMono := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases h : n = 0
    · subst h
      have h1 := hS.tIn_lt_tA (le_refl 1)
      rw [hS.tIn_one] at h1
      change t1pStairT S 0 < t1pStairT S (0 + 1)
      simp only [t1pStairT, zero_add, one_ne_zero, ite_true, ite_false]
      linarith
    · have hn : 1 ≤ n := by omega
      have e1 : t1pStairT S n = S.tA n := by simp [t1pStairT, h]
      have e2 : t1pStairT S (n + 1) = S.tA (n + 1) := by simp [t1pStairT]
      rw [e1, e2]
      have := hS.tA_lt_tOne hn; have := hS.tOne_lt_tB hn; have := hS.tB_eq_tIn_succ hn
      have := hS.tIn_lt_tA (by omega : 1 ≤ n + 1)
      linarith
  t_lt := by
    intro n
    by_cases h : n = 0
    · subst h; simp [t1pStairT, hS.Tstar_pos]
    · have hn : 1 ≤ n := by omega
      simp only [t1pStairT, h, ite_false]
      linarith [hS.tA_lt_tOne hn, hS.tOne_lt_tB hn, hS.tB_lt_Tstar hn]
  t_tendsto := by
    have h1 : Tendsto S.tIn atTop (𝓝 S.Tstar) := hS.tIn_tendsto
    have h2 : Tendsto (fun n ↦ S.tIn (n + 1)) atTop (𝓝 S.Tstar) := h1.comp (tendsto_add_atTop_nat 1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h : n ≠ 0 := by omega
      simp only [t1pStairT, h, ite_false]
      exact (hS.tIn_lt_tA hn).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h : n ≠ 0 := by omega
      simp only [t1pStairT, h, ite_false]
      rw [← hS.tB_eq_tIn_succ hn]
      linarith [hS.tA_lt_tOne hn, hS.tOne_lt_tB hn]
  A_pos := t1p_stairA_pos hW hP hε hε' hN1.le
  superexp := by
    intro q
    have hε2 : 0 < 1 - ε ^ 2 := by nlinarith
    have hc : 0 < 2 * ((1 - ε ^ 2) * W.cA) := by have := hW.cA_pos; positivity
    have ha : 1 < N1 ^ 25 := one_lt_pow₀ hN1 (by norm_num)
    filter_upwards [t1p_geom_le_doubleExp ha q, eventually_ge_atTop 1] with n hq hn
    have hNf := t1p_N_facts P hN1.le n hn
    have hN0 : 0 < N P N1 n := lt_of_lt_of_le one_pos hNf.1
    rw [t1p_stairA_succ, show t1pStairA W P ε N1 n = 2 * ((1 - ε ^ 2) * W.cA * N P N1 n ^ beta) by
      simp [t1pStairA, show n ≠ 0 by omega], t1p_N_succ hn]
    have hQ : 201 ≤ Q P (n + 1) := by unfold Q; have := hP.q0_large; omega
    have hsplit : (N P N1 n ^ Q P (n + 1)) ^ beta =
        N P N1 n ^ beta * N P N1 n ^ (beta * ((Q P (n + 1) : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      congr 1; ring
    have hexp : (25 : ℝ) ≤ beta * ((Q P (n + 1) : ℝ) - 1) := by
      unfold beta
      have : (201 : ℝ) ≤ (Q P (n + 1) : ℝ) := by exact_mod_cast hQ
      linarith
    have hbig : q ^ n ≤ N P N1 n ^ (beta * ((Q P (n + 1) : ℝ) - 1)) := by
      calc q ^ n ≤ (N1 ^ 25) ^ (2 ^ (n - 1)) := hq
        _ = (N1 ^ (2 ^ (n - 1))) ^ 25 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ N P N1 n ^ 25 := pow_le_pow_left₀ (by positivity) hNf.2 25
        _ = N P N1 n ^ (25 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
        _ ≤ N P N1 n ^ (beta * ((Q P (n + 1) : ℝ) - 1)) :=
            Real.rpow_le_rpow_of_exponent_le hNf.1 hexp
    rw [hsplit]
    have hb0 : 0 ≤ N P N1 n ^ beta := Real.rpow_nonneg hN0.le _
    calc q ^ n * (2 * ((1 - ε ^ 2) * W.cA * N P N1 n ^ beta))
        = 2 * ((1 - ε ^ 2) * W.cA) * N P N1 n ^ beta * q ^ n := by ring
      _ ≤ 2 * ((1 - ε ^ 2) * W.cA) * N P N1 n ^ beta * N P N1 n ^
          (beta * ((Q P (n + 1) : ℝ) - 1)) := by
          apply mul_le_mul_of_nonneg_left hbig
          exact mul_nonneg hc.le hb0
      _ = 2 * ((1 - ε ^ 2) * W.cA *
          (N P N1 n ^ beta * N P N1 n ^ (beta * ((Q P (n + 1) : ℝ) - 1)))) := by ring

/-- If `t_A(n) → T` and `t_A(1) ≤ t < T`, some stage `m ≥ 1` has `t_A(m) ≤ t < t_A(m + 1)`. -/
private theorem t1p_exists_stage {tA : ℕ → ℝ} {T t : ℝ} (hlim : Tendsto tA atTop (𝓝 T))
    (h1 : tA 1 ≤ t) (ht : t < T) :
    ∃ m : ℕ, 1 ≤ m ∧ tA m ≤ t ∧ t < tA (m + 1) := by
  classical
  have hev : ∀ᶠ j in atTop, t < tA j := hlim.eventually (lt_mem_nhds ht)
  rw [eventually_atTop] at hev
  obtain ⟨J, hJ⟩ := hev
  let p : ℕ → Prop := fun j ↦ 2 ≤ j ∧ t < tA j
  have hex : ∃ j, p j := ⟨max J 2, le_max_right _ _, hJ _ (le_max_left _ _)⟩
  let j₀ := Nat.find hex
  have hj₀ : p j₀ := Nat.find_spec hex
  have hmin : ∀ j, j < j₀ → ¬ p j := fun j hj ↦ Nat.find_min hex hj
  refine ⟨j₀ - 1, by omega, ?_, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    by_cases h2 : 2 ≤ j₀ - 1
    · exact hmin (j₀ - 1) (by omega) ⟨h2, hlt⟩
    · have : j₀ - 1 = 1 := by omega
      rw [this] at hlt
      linarith
  · have : j₀ - 1 + 1 = j₀ := by omega
    rw [this]; exact hj₀.2

/-- The back half of the assembly. From Theorem 7.2, Proposition 7.3 with its Lipschitz clause, the
initial readout and Theorem 7.6, an assembled solution on a readout in full standing has a staircase
and all the clauses of Theorem 1: a classical solution from `θ_in`, `u = 0`, the classes, smooth
forces supported in a fixed ball, the Biot–Savart velocity and the gradient bound
`|∇θ| ≥ A_{stage}/2`. -/
private theorem t1p_back (h72 : AssemblyFactsStatement) (h73 : AssembledDataClassStatement)
    (h73L : LipschitzClassBelowStatement) (hri : ReadoutInitialClosed)
    (h76 : BlowupReadoutStatement) {W : StageWindows} {A : TimeRegularity.Letters} {C : ℕ → ℝ}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hStd : StdHypFull W A C P B ε N1 k S) (hN1 : 1 < N1) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2)
    (hIA : Fields.IsAssembled W P ε N1 k S θ p fθ u fu) :
    ∃ Stc : Staircase S.Tstar,
    ClassicalBoussinesq 1 S.Tstar θ p u fu fθ ∧ (∀ t ∈ Ico 0 S.Tstar, InClassP (θ t) (u t)) ∧
    (∀ t ∈ Ico 0 S.Tstar, InClassP (fθ t) (fu t)) ∧
    (∀ T' < S.Tstar, 0 < T' → InLipschitzClass 1 T' θ u fθ fu) ∧
    HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
    θ 0 = thetaIn P.A0 P.chi0 ∧ u 0 = uIn ∧
    SmoothForce S.Tstar (fun z ↦ fθ z.1 z.2) ∧
    (∀ i : Fin 2, SmoothForce S.Tstar (fun z ↦ (fu z.1 z.2) i)) ∧
    (∃ R : ℝ, ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, R < ‖x‖ →
        θ t x = 0 ∧ curl2 (u t) x = 0 ∧ fθ t x = 0 ∧ fu t x = 0) ∧
    (∀ t ∈ Ico 0 S.Tstar, Differentiable ℝ (newtonPotential (curl2 (u t))) ∧
        ∀ x : R2, u t x = biotSavart (curl2 (u t)) x) ∧
    (∀ t ∈ Ico 0 S.Tstar, p t 0 = 0) ∧
    (∀ τ ∈ Ico 0 S.Tstar, ∃ x, gradSize (θ τ) x ≥ Stc.A (Stc.stage τ) / 2) ∧
    Tendsto (fun τ ↦ Stc.A (Stc.stage τ)) (𝓝[<] S.Tstar) atTop ∧
    (∀ M : ℝ, ∀ᶠ τ in 𝓝[<] S.Tstar, ∃ x, gradSize (θ τ) x ≥ M) ∧
    (∃ M, ∀ τ ∈ Ico 0 S.Tstar, ∀ x, |θ τ x| ≤ M) ∧
    (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] S.Tstar, ∃ x, |curl2 (u τ) x| ≥ M) ∧
    (∀ T' < S.Tstar, 0 < T' → ∀ θ' u', InLipschitzClass 1 T' θ' u' fθ fu →
        θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t) := by
  have hS : ReadoutFacts W P ε N1 k S := hStd.budg.skel.facts
  have hW : W.Valid := hStd.budg.skel.valid
  have hP : P.Admissible := hStd.budg.skel.admissible
  have hε : 0 < ε := hStd.budg.skel.eps_pos
  have hε' : ε ≤ 1 / 4 :=
    le_trans hStd.budg.skel.eps_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have H72 := h72 W A C P B ε N1 k S hStd
  have H73 := h73 W A C P B ε N1 k S hStd θ p fθ u fu hIA
  have H73L := h73L W A C P B ε N1 k S hStd θ p fθ u fu hIA
  have Hri := hri W A C P B ε N1 k S hStd θ p fθ u fu hIA
  have H76 := h76 W A C P B ε N1 k S hStd θ p fθ u fu hIA
  obtain ⟨H76a, H76b, H76c⟩ := H76
  obtain ⟨hθ0, hu0, -, -, hpt, -, -, hsupp, -, -, -⟩ := H73
  obtain ⟨θL, ψL, hL, rfl, rfl, rfl, rfl, rfl⟩ := hIA
  obtain ⟨H72o, -, -, H72c⟩ := H72 θL ψL hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hCB, hper, -⟩ := H72o
  obtain ⟨hSFθ, hSFu, -⟩ := H72c
  let Stc : Staircase S.Tstar := t1pStaircase hW hP hε hε' hN1 hS
  refine ⟨Stc, hCB, fun t ht ↦ (hpt t ht).2.2.2.2.1, fun t ht ↦ (hpt t ht).2.2.2.2.2.1, H73L,
    ?_, ?_, hθ0, hu0, hSFθ, hSFu, ⟨P.RH, hsupp⟩,
    fun t ht ↦ ⟨(hper t ht).2.2.2.2.2.2.2.2.1, (hper t ht).2.2.2.2.2.2.2.2.2.1⟩,
    fun t ht ↦ (hpt t ht).2.2.2.2.2.2.2.2.2.2, ?_, Staircase.tendsto_A_stage Stc, H76b.2, H76a.2.2,
    H76c.2, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) P.RH)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hx (hsupp 0 ⟨le_rfl, hS.Tstar_pos⟩ x (lt_of_not_ge h)).1
  · rw [hu0]
    refine HasCompactSupport.of_support_subset_isCompact isCompact_empty ?_
    intro x hx
    exact absurd rfl (Function.mem_support.mp hx)
  · intro τ hτ
    refine ⟨0, ?_⟩
    by_cases h1 : τ < S.tA 1
    · have hst : Stc.stage τ = 0 := t1p_staircase_stage_eq Stc 0 τ (by
        change τ ∈ Ico (t1pStairT S 0) (t1pStairT S (0 + 1))
        simp only [t1pStairT]; simpa using And.intro hτ.1 h1)
      rw [hst]
      change gradSize (Fields.thetaTot P S θL τ) 0 ≥ t1pStairA W P ε N1 0 / 2
      have := (Hri τ ⟨hτ.1, h1⟩).2
      simp only [t1pStairA, ite_true]
      linarith
    · rw [not_lt] at h1
      have hlimA : Tendsto S.tA atTop (𝓝 S.Tstar) := by
        have := Stc.t_tendsto
        refine (this.congr' ?_)
        filter_upwards [eventually_ge_atTop 1] with n hn
        change t1pStairT S n = S.tA n
        simp [t1pStairT, show n ≠ 0 by omega]
      obtain ⟨m, hm, hmτ, hτm⟩ := t1p_exists_stage hlimA h1 hτ.2
      have hst : Stc.stage τ = m := t1p_staircase_stage_eq Stc m τ (by
        change τ ∈ Ico (t1pStairT S m) (t1pStairT S (m + 1))
        simp only [t1pStairT, show m ≠ 0 by omega, show m + 1 ≠ 0 by omega, ite_false]
        exact ⟨hmτ, hτm⟩)
      rw [hst]
      change gradSize (Fields.thetaTot P S θL τ) 0 ≥ t1pStairA W P ε N1 m / 2
      have := (H76b.1 m hm τ ⟨hmτ, hτ.2⟩).2
      simp only [t1pStairA, show m ≠ 0 by omega, ite_false]
      linarith
  · intro T' hT' hT'0 θ' u' hcl' h0 h0'
    have hIco : Icc 0 T' ⊆ Ico 0 S.Tstar := Icc_subset_Ico_right hT'
    have hcontu : ContinuousOn (fun z : ℝ × R2 ↦ Fields.forceU P S θL ψL z.1 z.2)
        (Icc 0 T' ×ˢ univ) := by
      have : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.forceU P S θL ψL z.1 z.2)
          (Ico 0 S.Tstar ×ˢ univ) :=
        contDiffOn_euclidean.mpr fun i ↦ (hSFu i).smooth
      exact this.continuousOn.mono (prod_mono hIco subset_rfl)
    have hfuSm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.forceU P S θL ψL z.1 z.2)
        (Icc 0 T' ×ˢ univ) :=
      (contDiffOn_euclidean.mpr fun i ↦ (hSFu i).smooth).mono (prod_mono hIco subset_rfl)
    have hfuv : ∀ i : Fin 2, ∀ t ∈ Icc 0 T', ∀ x : R2, P.RH + 1 ≤ ‖x‖ →
        (Fields.forceU P S θL ψL t x) i = 0 := fun i t ht x hx ↦ by
      have := (hsupp t (hIco ht) x (by linarith)).2.2.2
      simp [this]
    have hub : ∀ i : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T', ∀ x : R2,
        |(Fields.forceU P S θL ψL t x) i| ≤ M := fun i ↦ by
      obtain ⟨M, hM0, hM⟩ := Kit.paramLinearOp_contDiffOn_aux_bound 0 T' (P.RH + 1)
        (fun t x ↦ (Fields.forceU P S θL ψL t x) i) (contDiffOn_euclidean.mp hfuSm i) (hfuv i) []
      exact ⟨M, hM0, fun t ht x ↦ by simpa [iteratedPartialDeriv_word] using hM t ht x⟩
    choose Mu _ _ using hub
    set VC : ℝ := (volume (Metric.closedBall (0 : R2) (P.RH + 1))).toReal ^ (1 / (2 : ℝ))
    exact SolutionConstruction.uniqueness_lipschitz 1 T' hT'0 _ θ' _ u' _ _ hcontu
        (H73L T' hT' hT'0) hcl'
      h0 h0'

/-- The `InXClass` clause, from `ClassicalInXClassStatement` and Theorem 7.5: the solution lies in
`InXClass` and solves `SolvesX` on each `[0, τ]`, and any solution of `SolvesX` in `InXClass` with
the same data equals it there. -/
private theorem t1p_xConjunct (hx : ClassicalInXClassStatement) (h75 : XClassUniquenessStatement)
    (T : ℝ) (θ p fθ : ℝ → R2 → ℝ)
    (u fu : ℝ → R2 → R2) (hCB : ClassicalBoussinesq 1 T θ p u fu fθ)
    (hLip : ∀ T' < T, 0 < T' → InLipschitzClass 1 T' θ u fθ fu)
    (hSθ : SmoothForce T (fun z ↦ fθ z.1 z.2))
    (hSu : ∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i))
    (hR : ∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ →
      θ t x = 0 ∧ curl2 (u t) x = 0 ∧ fθ t x = 0 ∧ fu t x = 0)
    (hBS : ∀ t ∈ Ico 0 T, Differentiable ℝ (newtonPotential (curl2 (u t))) ∧
      ∀ x : R2, u t x = biotSavart (curl2 (u t)) x)
    (hvel : VelSupported T u) :
    ∀ τ : ℝ, 0 < τ → τ < T →
      InXClass τ θ u ∧ SolvesX τ θ u fθ fu (θ 0) (u 0) ∧
      ∀ (ϑ : ℝ → R2 → ℝ) (v : ℝ → R2 → R2), InXClass τ ϑ v → SolvesX τ ϑ v fθ fu (θ 0) (u 0) →
        ∀ t ∈ Icc 0 τ, ϑ t = θ t ∧ v t = u t := by
  intro τ hτ hτT
  have h := hx T θ p fθ u fu hCB hLip hSθ hSu hR hBS hvel τ hτ hτT
  exact ⟨h.1, h.2.1, h75 T θ p fθ u fu hCB hLip hSθ hSu hR τ hτ hτT⟩

end XClassBlowupOfPartsStatement

open Assembly.XClassBlowupOfPartsStatement in
/-- The twenty parts imply `XClassBlowupStatement`. -/
theorem XClassBlowupOfPartsStatement.proof : XClassBlowupOfPartsStatement := by
  intro hS hL hA hCLem h57 hMK h59 h61 hT hO hD hH hAsm h72 h73 h73L hri h76 hx h75 A₀ hA₀ χ₀ hχ₀
  obtain ⟨W, A, C, P, B, ε, N1, Lc, Cprime, cj, LC, rfrak, hStd, hPA, hPχ, hlarge, -, -, -, -⟩ :=
    t1p_front_v3 hS hL hA h59 hT hO hD hH hCLem h61 hMK h57 A₀ hA₀ χ₀ hχ₀
  have hN1 : 1 < N1 := lt_trans (Real.one_lt_exp_iff.2 one_pos) hlarge.exp_one_lt
  obtain ⟨θ, p, fθ, u, fu, hIA⟩ := hAsm W A C P B ε N1 _ _ hStd
  obtain ⟨Stc, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14,
      c15, c16, c17, c18, c19⟩ :=
    t1p_back h72 h73 h73L hri h76 hStd hN1 θ p fθ u fu hIA
  obtain ⟨θL, ψL, hLO, -, hu, -, -, -⟩ := hIA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, huvan⟩ := (h72 W A C P B ε N1 _ _ hStd θL ψL hLO).1
  have hvel : VelSupported _ u := ⟨P.RH, fun t ht x hx ↦ by rw [hu]; exact huvan t ht x hx⟩
  have hT : 0 < SkeletonReadout.Tstar _ := (hStd.budg.skel.facts).Tstar_pos
  subst hPA hPχ
  exact ⟨_, hT, Stc, θ, p, fθ, u, fu, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
      c13, c14, c15, c16,
    c17, c18, c19, t1p_xConjunct hx h75 _ θ p fθ u fu c1 c4 c9 c10 c11 c12 hvel⟩

end AffineCore.Assembly
