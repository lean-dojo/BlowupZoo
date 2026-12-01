/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Accumulation
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.ReadoutAt

/-!
# Causality of the protocol

We prove `CausalityClosed`: two order sequences `k` and `k'` that agree up to stage `m` produce the
same protocol up to stage `m`. Stage inputs at stage `n` depend only on `k n`, the history at stage
`i` only on the schedule up to `i`, and so the setups, outputs, planting times and gradient scales
agree.
-/

public section

noncomputable section

open Set

namespace AffineCore.StageAnalysis

open Skeleton.StageAux

namespace CausalityClosed

/-- The log gain of stage `n` depends only on `k n`. -/
private theorem logGain (P : DesignParams) (N1 : ℝ) {k k' : ℕ → ℕ} {n : ℕ}
    (h : k n = k' n) : AffineCore.logGain P N1 k n = AffineCore.logGain P N1 k' n := by
  change ((k n : ℝ) + 5 + beta) * Real.log (N P N1 n) =
      ((k' n : ℝ) + 5 + beta) * Real.log (N P N1 n)
  rw [h]

/-- The seed amplitude of stage `n` depends only on `k n`. -/
private theorem thetaSeed (P : DesignParams) (N1 : ℝ) {k k' : ℕ → ℕ} {n : ℕ}
    (h : k n = k' n) : AffineCore.thetaSeed P N1 k n = AffineCore.thetaSeed P N1 k' n := by
  delta AffineCore.thetaSeed
  rw [h]

/-- The schedule of stage `n` depends only on `k n`. -/
private theorem scheduleOf (CS : ℝ) (P : DesignParams) (N1 : ℝ) {k k' : ℕ → ℕ} {n : ℕ}
    (h : k n = k' n) : Protocol.scheduleOf CS P N1 k n = Protocol.scheduleOf CS P N1 k' n := by
  funext a b
  delta Protocol.scheduleOf
  rw [logGain P N1 h, thetaSeed P N1 h]

/-- The setup built from a history at stage `i` depends only on the schedule at stage `i + 1`. -/
private theorem setupFrom (pr : SteerProfiles) {sched sched' : ℕ → ℝ → ℝ → StageInputs}
    {i : ℕ} (H : History i) (h : sched (i + 1) = sched' (i + 1)) :
    Protocol.setupFrom pr sched H = Protocol.setupFrom pr sched' H := by
  delta Protocol.setupFrom
  rw [h]

/-- Two schedules that agree up to stage `m` give the same history at every stage `i ≤ m`. -/
private theorem history (pr : SteerProfiles) (th : StageField.Thresholds)
    {sched sched' : ℕ → ℝ → ℝ → StageInputs} (H0 : History 0) (m : ℕ)
    (h : ∀ n, n ≤ m → sched n = sched' n) :
    ∀ i, i ≤ m → Protocol.history pr th sched H0 i = Protocol.history pr th sched' H0 i := by
  intro i
  induction i with
  | zero => intro; rfl
  | succ i ih =>
    intro hi
    change Protocol.advance (Protocol.history pr th sched H0 i) (Protocol.StageSetup.out pr th
        (Protocol.setupFrom pr sched (Protocol.history pr th sched H0 i))) =
      Protocol.advance (Protocol.history pr th sched' H0 i) (Protocol.StageSetup.out pr th
        (Protocol.setupFrom pr sched' (Protocol.history pr th sched' H0 i)))
    rw [ih (by omega), setupFrom pr _ (h (i + 1) (by omega))]

/-- Order sequences that agree up to stage `m` give the same stage setup at every stage up to
`m`. -/
private theorem stageSetup (W : StageWindows) (P : DesignParams) (N1 : ℝ) {k k' : ℕ → ℕ}
    {m : ℕ} (hk : ∀ j, j ≤ m → k j = k' j) {i : ℕ} (hi : i + 1 ≤ m) :
    Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) i =
      Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k') i := by
  have hs : ∀ n, n ≤ m → Protocol.scheduleOf W.CS P N1 k n = Protocol.scheduleOf W.CS P N1 k' n :=
    fun n hn ↦ scheduleOf W.CS P N1 (hk n hn)
  change Protocol.setupFrom (Protocol.protocolData W.CS P N1 k).pr (Protocol.scheduleOf W.CS P N1 k)
      (Protocol.history (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th (Protocol.scheduleOf W.CS P N1 k)
        (Protocol.protocolData W.CS P N1 k).H0 i) =
    Protocol.setupFrom (Protocol.protocolData W.CS P N1 k).pr (Protocol.scheduleOf W.CS P N1 k')
      (Protocol.history (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th (Protocol.scheduleOf W.CS P N1 k')
        (Protocol.protocolData W.CS P N1 k).H0 i)
  rw [history _ _ _ m hs i (by omega),
    setupFrom _ _ (hs (i + 1) hi)]

/-- Order sequences that agree up to stage `m` give the same stage output at every stage up to
`m`. -/
private theorem stageOut (W : StageWindows) (P : DesignParams) (N1 : ℝ) {k k' : ℕ → ℕ}
    {m : ℕ} (hk : ∀ j, j ≤ m → k j = k' j) {i : ℕ} (hi : i + 1 ≤ m) :
    Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) i =
      Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k') i := by
  change Protocol.StageSetup.out _ _
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) i) =
    Protocol.StageSetup.out _ _
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k') i)
  rw [stageSetup W P N1 hk hi]
  rfl

/-- Order sequences that agree up to stage `m` give the same planting times up to `m`. -/
private theorem tIn (W : StageWindows) (P : DesignParams) (N1 : ℝ) {k k' : ℕ → ℕ}
    {m : ℕ} (hk : ∀ j, j ≤ m → k j = k' j) {i : ℕ} (hi : i ≤ m) :
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) i =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k') i := by
  have hs : ∀ n, n ≤ m → Protocol.scheduleOf W.CS P N1 k n = Protocol.scheduleOf W.CS P N1 k' n :=
    fun n hn ↦ scheduleOf W.CS P N1 (hk n hn)
  change (Protocol.history (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th (Protocol.scheduleOf W.CS P N1 k)
        (Protocol.protocolData W.CS P N1 k).H0 i).tin =
    (Protocol.history (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th (Protocol.scheduleOf W.CS P N1 k')
        (Protocol.protocolData W.CS P N1 k).H0 i).tin
  rw [history _ _ _ m hs i hi]

/-- Order sequences that agree up to stage `m` give the same times `t_in`, `t_a`, `t₁`, `t_b`, the
same kick and the same gradient scale at every stage `i` with `i + 1 ≤ m`. -/
private theorem data (W : StageWindows) (P : DesignParams) (N1 : ℝ) {k k' : ℕ → ℕ}
    {m : ℕ} (hk : ∀ j, j ≤ m → k j = k' j) {i : ℕ} (hi : i + 1 ≤ m) :
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) i =
        Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k') i ∧
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) i =
        Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k') i ∧
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) i =
        Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k') i ∧
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) i =
        Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k') i ∧
      Protocol.Readout.lam (Protocol.protocolData W.CS P N1 k) i =
        Protocol.Readout.lam (Protocol.protocolData W.CS P N1 k') i ∧
      Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) i =
        Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k') i := by
  change (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) i).frozen.tin =
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k') i).frozen.tin ∧
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) i).frozen.ta =
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k') i).frozen.ta ∧
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) i).frozen.t1 =
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k') i).frozen.t1 ∧
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) i).frozen.tb =
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k') i).frozen.tb ∧
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) i).frozen.lam =
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k') i).frozen.lam ∧
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) i).sigma =
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k') i).sigma
  rw [stageOut W P N1 hk hi]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A time between `τ 0` and some `τ (n + 1)` lies in a stage interval `[τ n, τ (n + 1))`. -/
private theorem cover {τ : ℕ → ℝ} {t : ℝ} (h0 : τ 0 ≤ t) (hex : ∃ n, t < τ (n + 1)) :
    ∃ n, τ n ≤ t ∧ t < τ (n + 1) := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h : Nat.find hex = 0
  · rw [h]
    exact h0
  · obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin := Nat.find_min hex (show p < Nat.find hex by omega)
    rw [hp]
    exact not_lt.mp hmin

/-- Strictly increasing planting times of the readout give strictly increasing planting times of the
protocol data. -/
private theorem strictMono (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (h : StrictMono (Protocol.readout W P N1 k).tIn) :
    StrictMono (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k)) := by
  intro a b hab
  have := h (Nat.succ_lt_succ hab)
  rwa [Skeleton.StageAux.Bridge.readout_tIn_succ, Skeleton.StageAux.Bridge.readout_tIn_succ] at this

/-- The readout at stage `0`: planting, target and landing times `0`, no kick, and gradient scale
`σ₀`. -/
private theorem at_zero (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tIn 0 = 0 ∧ (Protocol.readout W P N1 k).tA 0 = 0 ∧
      (Protocol.readout W P N1 k).tOne 0 = 0 ∧ (Protocol.readout W P N1 k).tB 0 = 0 ∧
      (Protocol.readout W P N1 k).lam 0 = 0 ∧ (Protocol.readout W P N1 k).sigma 0 = P.sigma0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, Bridge.readout_sigma_zero W P N1 k⟩

end CausalityClosed

open StageAnalysis.CausalityClosed in
/-- Two admissible order sequences that agree up to stage `m`, with increasing planting times and
their schedule facts, give the same readout up to stage `m` as long as neither protocol defaults up
to stage `m`. -/
theorem CausalityClosed.proof : CausalityClosed := by
  intro W P εs N1 k k' _ _ _ _ _ _ hSM hSM' _ _ m hND hkk
  have hmono := strictMono W P N1 k hSM
  have hmono' := strictMono W P N1 k' hSM'
  have hT : ∀ i, i ≤ m → Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) i =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k') i :=
    fun i hi ↦ tIn W P N1 hkk hi
  have hSO : ∀ i, i + 1 ≤ m → Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) i =
      Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k') i :=
    fun i hi ↦ stageOut W P N1 hkk hi
  have hSS : ∀ i, i + 1 ≤ m → Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) i =
      Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k') i :=
    fun i hi ↦ stageSetup W P N1 hkk hi
  have hA : ∀ j, j ≤ m →
      (Protocol.readout W P N1 k).tIn j = (Protocol.readout W P N1 k').tIn j ∧
      (Protocol.readout W P N1 k).tA j = (Protocol.readout W P N1 k').tA j ∧
      (Protocol.readout W P N1 k).tOne j = (Protocol.readout W P N1 k').tOne j ∧
      (Protocol.readout W P N1 k).tB j = (Protocol.readout W P N1 k').tB j ∧
      (Protocol.readout W P N1 k).lam j = (Protocol.readout W P N1 k').lam j ∧
      (Protocol.readout W P N1 k).sigma j = (Protocol.readout W P N1 k').sigma j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := at_zero W P N1 k
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := at_zero W P N1 k'
      exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm,
        a5.trans b5.symm, a6.trans b6.symm⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Bridge.readout_tIn_succ, Bridge.readout_tIn_succ, Bridge.readout_tA_succ,
        Bridge.readout_tA_succ, Bridge.readout_tOne_succ, Bridge.readout_tOne_succ,
        Bridge.readout_tB_succ, Bridge.readout_tB_succ, Bridge.readout_lam_succ,
        Bridge.readout_lam_succ, Bridge.readout_sigma_succ, Bridge.readout_sigma_succ]
      exact data W P N1 hkk (by omega)
  have h0lt : ∀ t : ℝ, t < 1 →
      ((Protocol.readout W P N1 k).psi t = (Protocol.readout W P N1 k').psi t ∧
        (Protocol.readout W P N1 k).psidot t = (Protocol.readout W P N1 k').psidot t) := by
    intro t ht1
    have h1 : t < (Protocol.protocolData W.CS P N1 k).H0.tin := ht1
    have h1' : t < (Protocol.protocolData W.CS P N1 k').H0.tin := ht1
    rw [Bridge.readout_psi_eq_of_lt W P N1 k h1, Bridge.readout_psi_eq_of_lt W P N1 k' h1',
      Bridge.readout_psidot_eq_of_lt W P N1 k h1, Bridge.readout_psidot_eq_of_lt W P N1 k' h1']
    exact ⟨rfl, rfl⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    have htB0 : (Protocol.readout W P N1 k).tB 0 = 0 := (at_zero W P N1 k).2.2.2.1
    refine ⟨hA, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun j hj1 hj0 ↦ absurd (hj1.trans hj0) (by norm_num)⟩
    · have : t ≤ 0 := by rw [← htB0]; exact ht.2
      exact (h0lt t (by linarith)).1
    · have : t < 0 := by rw [← htB0]; exact ht.2
      exact (h0lt t (by linarith)).2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have htBn : (Protocol.readout W P N1 k).tB (n + 1) =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := Bridge.readout_tB_succ W P N1 k n
  have htBeq : Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k') n :=
    (data W P N1 hkk le_rfl).2.2.2.1
  have hsucc : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := Protocol.tIn_succ _ n
  have hsucc' : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k') (n + 1) =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k') n := Protocol.tIn_succ _ n
  have hidxB : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) = n + 1 :=
    Protocol.stageIndex_eq _ hmono hsucc.le (by rw [← hsucc]; exact hmono (by omega))
  have hidxB' : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k')
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k') n) = n + 1 :=
    Protocol.stageIndex_eq _ hmono' hsucc'.le (by rw [← hsucc']; exact hmono' (by omega))
  have h0B : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := by
    rw [← hsucc]
    exact hmono.monotone (Nat.zero_le _)
  have h1B : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := h0B
  have h1B' : (Protocol.protocolData W.CS P N1 k').H0.tin ≤
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k') n := by rw [← htBeq]; exact h0B
  have hcov : ∀ t : ℝ, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n →
      ∃ i, i ≤ n ∧ Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) i ≤ t ∧
        t < Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (i + 1) ∧
        Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = i ∧
        Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k') t = i := by
    intro t h0 hlt
    obtain ⟨i, hi1, hi2⟩ :=
      cover (τ := Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k)) h0
        ⟨n, by rwa [hsucc]⟩
    have hin : i ≤ n := by
      by_contra h
      have := hmono.monotone (show n + 1 ≤ i by omega)
      rw [hsucc] at this
      linarith
    refine ⟨i, hin, hi1, hi2, Protocol.stageIndex_eq _ hmono hi1 hi2,
      Protocol.stageIndex_eq _ hmono' ?_ ?_⟩
    · rw [← hT i (by omega)]
      exact hi1
    · rw [← hT (i + 1) (by omega)]
      exact hi2
  have htin1 : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 = 1 := rfl
  refine ⟨hA, fun t ht ↦ ?_, fun t ht ↦ ?_, fun j hj1 hjm t ht ↦ ?_⟩
  · rcases lt_or_ge t 1 with ht1 | ht1
    · exact (h0lt t ht1).1
    rw [htBn] at ht
    have h0t : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t := by linarith
    have ht1k : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t := ht1
    have ht1k' : (Protocol.protocolData W.CS P N1 k').H0.tin ≤ t := ht1
    rcases ht.2.lt_or_eq with hlt | heq
    · obtain ⟨i, hin, _, _, hidx, hidx'⟩ := hcov t h0t hlt
      rw [Bridge.readout_psi_eq W P N1 k ht1k hidx, Bridge.readout_psi_eq W P N1 k' ht1k' hidx',
        hSO i (by omega)]
    · subst heq
      rw [Bridge.readout_psi_at_tB W P N1 k h1B hidxB]
      have h' := Bridge.readout_psi_at_tB W P N1 k' h1B' hidxB'
      rw [← htBeq] at h'
      rw [h', hSO n (by omega)]
  · rcases lt_or_ge t 1 with ht1 | ht1
    · exact (h0lt t ht1).2
    rw [htBn] at ht
    have h0t : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t := by linarith
    have ht1k : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t := ht1
    have ht1k' : (Protocol.protocolData W.CS P N1 k').H0.tin ≤ t := ht1
    obtain ⟨i, hin, _, _, hidx, hidx'⟩ := hcov t h0t ht.2
    rw [Bridge.readout_psidot_eq W P N1 k ht1k hidx,
      Bridge.readout_psidot_eq W P N1 k' ht1k' hidx', hSS i (by omega), hSO i (by omega)]
    rfl
  · obtain ⟨jv, rfl⟩ : ∃ jv, j = jv + 1 := ⟨j - 1, by omega⟩
    have hjn : jv ≤ n := by omega
    rw [htBn, Bridge.readout_tIn_succ] at ht
    have h0t : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t :=
      (hmono.monotone (Nat.zero_le jv)).trans ht.1
    have hp : (Protocol.readout W P N1 k).p (jv + 1) = (Protocol.readout W P N1 k').p (jv + 1) := by
      rw [Bridge.readout_p_succ, Bridge.readout_p_succ]
      change (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) jv).P.p (Fin.last jv) =
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k') jv).P.p (Fin.last jv)
      rw [hSO jv (by omega)]
    have hMTO :
        (Protocol.readout W P N1 k).M (jv + 1) t = (Protocol.readout W P N1 k').M (jv + 1) t ∧
        (Protocol.readout W P N1 k).Theta (jv + 1) t =
          (Protocol.readout W P N1 k').Theta (jv + 1) t ∧
        (Protocol.readout W P N1 k).Omega (jv + 1) t =
          (Protocol.readout W P N1 k').Omega (jv + 1) t := by
      rcases ht.2.lt_or_eq with hlt | heq
      · obtain ⟨i, hin, _, hi2, hidx, hidx'⟩ := hcov t h0t hlt
        have hji : jv < i + 1 := by
          by_contra h
          have := hmono.monotone (show i + 1 ≤ jv by omega)
          linarith [ht.1]
        refine ⟨?_, ?_, ?_⟩
        · rw [Bridge.readout_M_eq W P N1 k hidx ⟨jv, hji⟩,
            Bridge.readout_M_eq W P N1 k' hidx' ⟨jv, hji⟩, hSO i (by omega)]
        · rw [Bridge.readout_Theta_eq W P N1 k hidx ⟨jv, hji⟩,
            Bridge.readout_Theta_eq W P N1 k' hidx' ⟨jv, hji⟩, hSO i (by omega)]
        · rw [Bridge.readout_Omega_eq W P N1 k hidx ⟨jv, hji⟩,
            Bridge.readout_Omega_eq W P N1 k' hidx' ⟨jv, hji⟩, hSO i (by omega)]
      · subst heq
        have hjl : jv < n + 1 := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [Bridge.readout_M_at_tB W P N1 k hidxB ⟨jv, hjl⟩]
          have h' := Bridge.readout_M_at_tB W P N1 k' hidxB' ⟨jv, hjl⟩
          rw [← htBeq] at h'
          rw [h', hSO n (by omega)]
        · rw [Bridge.readout_Theta_at_tB W P N1 k hidxB ⟨jv, hjl⟩]
          have h' := Bridge.readout_Theta_at_tB W P N1 k' hidxB' ⟨jv, hjl⟩
          rw [← htBeq] at h'
          rw [h', hSO n (by omega)]
        · rw [Bridge.readout_Omega_at_tB W P N1 k hidxB ⟨jv, hjl⟩]
          have h' := Bridge.readout_Omega_at_tB W P N1 k' hidxB' ⟨jv, hjl⟩
          rw [← htBeq] at h'
          rw [h', hSO n (by omega)]
    obtain ⟨hM, hΘ, hΩ⟩ := hMTO
    have hz : (Protocol.readout W P N1 k).zeta (jv + 1) t =
        (Protocol.readout W P N1 k').zeta (jv + 1) t := by
      change Mat2.cotrans ((Protocol.readout W P N1 k).M (jv + 1) t)
          ((Protocol.readout W P N1 k).p (jv + 1)) =
        Mat2.cotrans ((Protocol.readout W P N1 k').M (jv + 1) t)
          ((Protocol.readout W P N1 k').p (jv + 1))
      rw [hM, hp]
    refine ⟨hM, hz, ?_, hΘ, hΩ⟩
    change Real.arcsin ((Mat2.unitVec ((Protocol.readout W P N1 k).zeta (jv + 1) t)) 0) =
      Real.arcsin ((Mat2.unitVec ((Protocol.readout W P N1 k').zeta (jv + 1) t)) 0)
    rw [hz]

end AffineCore.StageAnalysis
