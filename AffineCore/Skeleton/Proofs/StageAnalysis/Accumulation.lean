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
import CAS.ExactTactic

/-!
# The planting times accumulate

We prove `AccumulationClosed`: under the standing hypotheses the planting times of the protocol
readout increase to a finite limit `T_*`. The stage lengths are bounded by a sequence that at least
halves from one stage to the next, so a telescoping sum bounds every planting time (`telescope`).
The first stage is computed from Proposition 4.7.
-/

public section

noncomputable section

open Set

namespace AffineCore.StageAnalysis

namespace AccumulationClosed

/-- If the steps `τ (i + 1) - τ i` are at most `x i` and `x` halves at each step, then
`τ (i + K) ≤ τ i + 2 (x i - x (i + K))`. -/
private theorem telescope {τ x : ℕ → ℝ}
    (hstep : ∀ i, τ (i + 1) - τ i ≤ x i) (hx : ∀ i, x (i + 1) ≤ x i / 2) (i : ℕ) :
    ∀ K, τ (i + K) ≤ τ i + 2 * (x i - x (i + K)) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 := hstep (i + K)
    have h2 := hx (i + K)
    rw [show i + (K + 1) = i + K + 1 from (Nat.add_assoc i K 1).symm]
    linarith

/-- A sequence that increases strictly from index `1` on is monotone from `m ≥ 1` on. -/
theorem mono {τ : ℕ → ℝ} (h : ∀ m, 1 ≤ m → τ m < τ (m + 1))
    {m : ℕ} (hm : 1 ≤ m) : ∀ K, τ m ≤ τ (m + K) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have := h (m + K) (by omega)
    rw [show m + (K + 1) = m + K + 1 from (Nat.add_assoc m K 1).symm]
    linarith

end AccumulationClosed

open StageAnalysis.AccumulationClosed Skeleton.StageAux in
/-- Under the standing hypotheses the planting times accumulate. Derived from Proposition 4.7
(`FirstStageGrowthStatement`). -/
theorem AccumulationClosed.proof (h47 : FirstStageGrowthStatement) : AccumulationClosed := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hk hSF hND hH _ _
  have hchain : ∀ m, 1 ≤ m →
      (Protocol.readout W P N1 k).tIn m < (Protocol.readout W P N1 k).tIn (m + 1) := by
    intro m hm
    obtain ⟨h1, h2, h3, h4⟩ := (hH (m + 1) (by omega)).1.times m hm (Nat.lt_succ_self m)
    linarith
  have hone : (Protocol.readout W P N1 k).tIn 1 = 1 := (hH 2 le_rfl).1.tIn_one
  have hσpos : ∀ n, 0 < (Protocol.readout W P N1 k).sigma n := fun n ↦
    (hH (n + 2) (by omega)).1.sigma_pos n (by omega)
  have hsep : ∀ j, 1 ≤ j →
      (Protocol.readout W P N1 k).sigma (j - 1) ≤ εs * (Protocol.readout W P N1 k).sigma j := by
    intro j hj
    exact ((hH (j + 1) (by omega)).1.clock_sep j hj (by omega)).1
  have hlen : ∀ n, 2 ≤ n →
      (Protocol.readout W P N1 k).tIn (n + 1) - (Protocol.readout W P N1 k).tIn n ≤
        W.CS / (Protocol.readout W P N1 k).sigma (n - 2) := by
    intro n hn
    have h := (hH (n + 1) (by omega)).1.stage_len n hn (Nat.lt_succ_self n)
    have h4 := ((hH (n + 1) (by omega)).1.times n (by omega) (Nat.lt_succ_self n)).2.2.2
    rw [h4] at h
    exact h
  have hCS : 0 < W.CS := lt_trans one_pos hW.CS_gt
  have hstep : ∀ i, (fun j ↦ (Protocol.readout W P N1 k).tIn (j + 2)) (i + 1) -
      (fun j ↦ (Protocol.readout W P N1 k).tIn (j + 2)) i ≤
        (fun j ↦ W.CS / (Protocol.readout W P N1 k).sigma j) i := by grind
  have hhalf : ∀ i, (fun j ↦ W.CS / (Protocol.readout W P N1 k).sigma j) (i + 1) ≤
      (fun j ↦ W.CS / (Protocol.readout W P N1 k).sigma j) i / 2 := by
    intro i
    have hs := hsep (i + 1) (by omega)
    rw [Nat.add_sub_cancel] at hs
    have hεh : εs ≤ 1 / 2 := hSE.epss_le_half
    have hi := hσpos i
    have h2 :
        2 * (Protocol.readout W P N1 k).sigma i ≤ (Protocol.readout W P N1 k).sigma (i + 1) := by
      nlinarith
    change W.CS / (Protocol.readout W P N1 k).sigma (i + 1) ≤
      W.CS / (Protocol.readout W P N1 k).sigma i / 2
    rw [div_div, mul_comm]
    exact div_le_div_of_nonneg_left hCS.le (by positivity) h2
  have htel : ∀ i K, (Protocol.readout W P N1 k).tIn (i + 2 + K) ≤
      (Protocol.readout W P N1 k).tIn (i + 2) +
        2 * (W.CS / (Protocol.readout W P N1 k).sigma i) := by
    intro i K
    have h := telescope (τ := fun j ↦ (Protocol.readout W P N1 k).tIn (j + 2))
      (x := fun j ↦ W.CS / (Protocol.readout W P N1 k).sigma j) hstep hhalf i K
    have hx0 : 0 ≤ W.CS / (Protocol.readout W P N1 k).sigma (i + K) := (div_pos hCS (hσpos _)).le
    have e : i + K + 2 = i + 2 + K := by ring
    simp only [e] at h
    linarith
  have hmono : ∀ a b, 1 ≤ a → a ≤ b →
      (Protocol.readout W P N1 k).tIn a ≤ (Protocol.readout W P N1 k).tIn b := by
    intro a b ha hab
    obtain ⟨K, rfl⟩ : ∃ K, b = a + K := ⟨b - a, by omega⟩
    exact mono hchain ha K
  have hCT : W.CT = 2 * W.CS := rfl
  have hall : ∀ m, 2 ≤ m → ∀ n, (Protocol.readout W P N1 k).tIn (n + 1) ≤
      (Protocol.readout W P N1 k).tIn m + W.CT / (Protocol.readout W P N1 k).sigma (m - 2) := by
    intro m hm n
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
    rw [Nat.add_sub_cancel, hCT, mul_div_assoc]
    rcases Nat.lt_or_ge (n + 1) (i + 2) with h | h
    · have h1 := hmono (n + 1) (i + 2) (by omega) h.le
      have h2 : 0 ≤ W.CS / (Protocol.readout W P N1 k).sigma i := (div_pos hCS (hσpos i)).le
      linarith
    · obtain ⟨K, hK⟩ : ∃ K, n + 1 = i + 2 + K := ⟨n + 1 - (i + 2), by omega⟩
      rw [hK]
      exact htel i K
  have hρ : ∀ n, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n =
      (Protocol.readout W P N1 k).tIn (n + 1) := fun n ↦ (Bridge.readout_tIn_succ W P N1 k n).symm
  have hT : (Protocol.readout W P N1 k).Tstar =
      ⨆ n, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := rfl
  have hbdd :
      BddAbove (Set.range fun n ↦ Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n) := by
    refine ⟨(Protocol.readout W P N1 k).tIn 2 + W.CT / (Protocol.readout W P N1 k).sigma 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    change Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ _
    rw [hρ]
    exact hall 2 le_rfl n
  have hleT : ∀ n, (Protocol.readout W P N1 k).tIn (n + 1) ≤ (Protocol.readout W P N1 k).Tstar := by
    intro n
    rw [hT, ← hρ n]
    exact le_ciSup hbdd n
  refine ⟨fun m hm ↦ ⟨hchain m hm, (hchain m hm).trans_le (hleT m)⟩, ?_, ?_, ?_⟩
  · intro T hTlt
    rw [hT] at hTlt
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hTlt
    rw [hρ] at hn
    exact ⟨n + 1, by omega, hn⟩
  · intro m hm
    have : (Protocol.readout W P N1 k).Tstar ≤
        (Protocol.readout W P N1 k).tIn m + W.CT / (Protocol.readout W P N1 k).sigma (m - 2) := by
      rw [hT]
      exact ciSup_le fun n ↦ by rw [hρ]; exact hall m hm n
    linarith
  · have h3 : (Protocol.readout W P N1 k).Tstar ≤
        (Protocol.readout W P N1 k).tIn 2 + W.CT / (Protocol.readout W P N1 k).sigma 0 := by
      rw [hT]
      exact ciSup_le fun n ↦ by rw [hρ]; exact hall 2 le_rfl n
    have hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k 1 :=
      ((hH 2 le_rfl).1.ramp_done 1 le_rfl one_lt_two).1
    have h47' := h47 W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hk (hND 1 le_rfl) hSF
    have htA : (Protocol.readout W P N1 k).tA 1 =
        (Protocol.readout W P N1 k).tIn 1 +
          logGain P N1 k 1 / (Protocol.readout W P N1 k).Gam P N1 k 1 :=
      h47'.2.1
    have htIn2 : (Protocol.readout W P N1 k).tIn 2 = (Protocol.readout W P N1 k).tB 1 :=
      ((hH 2 le_rfl).1.times 1 le_rfl one_lt_two).2.2.2.symm
    have htB : (Protocol.readout W P N1 k).tB 1 =
        (Protocol.readout W P N1 k).tA 1 + 1 / (Protocol.readout W P N1 k).Gam P N1 k 1 +
          (1 + 1 / P.Lambda1) / (Protocol.readout W P N1 k).Gam P N1 k 1 := by rfl
    have hΛ : 1 ≤ P.Lambda1 := by
      have h1 := hPW.Lambda1_ge
      have h2 := hPW.vbar_lt_cLam
      have h3 := hW.vbar_gt
      have h4 := hP.one_le_H2
      nlinarith
    have hinv : 1 / P.Lambda1 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hΛ
    have key : (Protocol.readout W P N1 k).tIn 2 - 1 =
        (logGain P N1 k 1 + 2 + 1 / P.Lambda1) / (Protocol.readout W P N1 k).Gam P N1 k 1 := by cas
    have hfrac : (logGain P N1 k 1 + 2 + 1 / P.Lambda1) / (Protocol.readout W P N1 k).Gam P N1 k 1 ≤
        (logGain P N1 k 1 + 3) / (Protocol.readout W P N1 k).Gam P N1 k 1 :=
      div_le_div_of_nonneg_right (by linarith) hΓ.le
    change (Protocol.readout W P N1 k).Tstar - 1 ≤
      (logGain P N1 k 1 + 3) / (Protocol.readout W P N1 k).Gam P N1 k 1 +
        W.CT / (Protocol.readout W P N1 k).sigma 0
    linarith

end AffineCore.StageAnalysis
