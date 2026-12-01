/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.OrderZero
import AffineCore.Design.Statement.StageAnalysis
public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Gauge.Proofs.TimeRegularity.AngleGapSizes
import AffineCore.Skeleton.Proofs.ScheduleFactsClosed

/-!
# Order zero size Z7: the angles between layers

On the window of stage `l`, the angle from layer `p ≥ 1` to a later layer lies between `c_ϑ s_{p+1}`
and `(1 + ε) C_ϑ s_{p+1}`, and the angle from the base is near `s_*` (`SizesZ7Closed.proof`). The
angle is a sum of gaps (Z1) and the schedule makes the later gaps small.
-/

public section

open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity



namespace SizesZ7Closed

/-- A telescoping sum: `∑_{i < q ≤ k} (f q - f (q - 1)) = f k - f i`. -/
theorem sum_Ioc_sub (f : ℕ → ℝ) (i k : ℕ) (h : i ≤ k) :
    ∑ q ∈ Finset.Ioc i k, (f q - f (q - 1)) = f k - f i := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn, ih, Nat.add_sub_cancel]
    ring

/-- The angle between layers `i ≤ k` is the sum of the gaps from `i + 1` to `k`. -/
theorem thetaPair_eq_sum (S : SkeletonReadout) (i k : ℕ) (h : i ≤ k) (t : ℝ) :
    S.thetaPair i k t = ∑ q ∈ Finset.Ioc i k, S.vartheta q t := by
  simp only [SkeletonReadout.thetaPair, SkeletonReadout.vartheta]
  exact (sum_Ioc_sub (fun q ↦ S.tilt q t) i k h).symm

/-- Under Lemma S (d), the clock law of the schedule holds. -/
theorem clockLaw (W : StageWindows) (P : DesignParams) (ε N1 : ℝ)
    (S : SkeletonReadout) (hd : VorticityScaleBounds W P ε N1 S) (n : ℕ) :
    SchedClockLaw W P N1 S.sigma n := by
  refine ⟨hd.2.2.2.2.1, fun j hj _ ↦ ?_⟩
  obtain ⟨h₁, h₂, -⟩ := hd.2.2.2.1 j hj
  exact ⟨hd.2.2.2.2.2 j, h₁, h₂⟩

/-- The schedule tilt `tiltAlong` is the readout tilt `sTilt`. -/
theorem tiltAlong (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) :
    AffineCore.tiltAlong P N1 k S.sigma = S.sTilt P N1 k := by rfl

/-- Z7 at stage `l` from Lemma S (b), (d), (e) and the schedule facts. -/
theorem core (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (hd : VorticityScaleBounds W P ε N1 S)
    (he : AngleBounds W P ε N1 k S) (hSF : ScheduleFacts W P ε N1 k S.sigma) (l : ℕ) :
    SizesZ7 W P ε N1 k S l := by
  intro t ht
  have hI : ∀ j : ℕ, 1 ≤ j → j ≤ l → t ∈ S.Iwin j :=
    fun j hj hjl ↦ TimeRegularity.SizesZ1Closed.Wwin_subset_Iwin W P ε N1 k S
      hb j l hj hjl ht
  refine ⟨?_, ?_⟩
  · intro p kk hp hpk hkl
    have hsched := hSF l (clockLaw W P ε N1 S hd (l - 1))
    obtain ⟨-, -, hS3, hS4, -⟩ := hsched
    rw [tiltAlong] at hS3 hS4
    have hp1 : 2 ≤ p + 1 := by omega
    have hp1l : p + 1 ≤ l := by omega
    have hvt : ∀ q ∈ Finset.Ioc p kk,
        W.cvth * S.sTilt P N1 k q ≤ S.vartheta q t ∧ S.vartheta q t ≤ W.Cvth * S.sTilt P N1 k q ∧
          0 < S.vartheta q t := by
      intro q hq
      rw [Finset.mem_Ioc] at hq
      have hq2 : 2 ≤ q := by omega
      obtain ⟨h₁, h₂, -, -, h₅, -⟩ := he.2.1 q hq2 t (hI q (by omega) (by omega))
      exact ⟨h₁, h₂, h₅⟩
    have hsplit : S.thetaPair p kk t
        = S.vartheta (p + 1) t + ∑ q ∈ Finset.Ioc (p + 1) kk, S.vartheta q t := by
      rw [thetaPair_eq_sum S p kk hpk.le t,
        ← Finset.sum_Ioc_consecutive _ (Nat.le_succ p) (Nat.succ_le_of_lt hpk),
        Finset.sum_Ioc_succ_top le_rfl, Finset.Ioc_self, Finset.sum_empty, zero_add]
    obtain ⟨hlo, hhi, hpos⟩ := hvt (p + 1) (by rw [Finset.mem_Ioc]; omega)
    have htail_nonneg : 0 ≤ ∑ q ∈ Finset.Ioc (p + 1) kk, S.vartheta q t :=
      Finset.sum_nonneg fun q hq ↦
        (hvt q (by rw [Finset.mem_Ioc] at hq ⊢; omega)).2.2.le
    have htail_le : ∑ q ∈ Finset.Ioc (p + 1) kk, S.vartheta q t
        ≤ W.Cvth * ∑ q ∈ Finset.Ioc (p + 1) kk, S.sTilt P N1 k q := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q hq ↦
        (hvt q (by rw [Finset.mem_Ioc] at hq ⊢; omega)).2.1
    have hS4' : ∑ q ∈ Finset.Ioc (p + 1) kk, S.sTilt P N1 k q ≤ ε * S.sTilt P N1 k (p + 1) :=
      hS4 (p + 1) kk (by omega) (Nat.succ_le_of_lt hpk) hkl
    have hs_pos : 0 < S.sTilt P N1 k (p + 1) := (hS3.1 (p + 1) hp1 hp1l).1
    have hC_pos : 0 < W.Cvth := by
      have h : 0 < W.Cvth * S.sTilt P N1 k (p + 1) := hpos.trans_le hhi
      exact (pos_iff_pos_of_mul_pos h).mpr hs_pos
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      linarith
    · rw [hsplit]
      have h := mul_le_mul_of_nonneg_left hS4' hC_pos.le
      linarith
  · intro kk hk hkl
    exact he.2.2.2.1 kk hk t (hI kk hk hkl)

end SizesZ7Closed

/-- Z7 at every stage for every readout in standing, once `N₁` is past the threshold of the
schedule facts. -/
theorem SizesZ7Closed.proof : SizesZ7Closed := by
  intro W P B ε hW hP _ _
  by_cases hε : 0 < ε ∧ ε ≤ 1 / 2
  · obtain ⟨Nstar, hN⟩ := ScheduleFactsClosed.proof W hW P hP ε hε.1 hε.2
    refine ⟨Nstar, fun N1 hN1 k S h l _ ↦ ?_⟩
    exact TimeRegularity.SizesZ7Closed.core W P ε N1 k S h.facts.b h.facts.d h.facts.e
      (hN N1 hN1 k h.kAdmissible S.sigma) l
  · refine ⟨0, fun N1 _ k S h l _ ↦ ?_⟩
    exfalso
    refine hε ⟨h.eps_pos, ?_⟩
    have h4 : ε ≤ 1 / 4 := (h.eps_le.trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith

end AffineCore.TimeRegularity
