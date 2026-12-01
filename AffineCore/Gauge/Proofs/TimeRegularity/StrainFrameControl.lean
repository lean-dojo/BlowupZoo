/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Gauge.Framework.Ladder.Planar
import AffineCore.Gauge.Framework.Ladder.PiControl
public import AffineCore.Gauge.Framework.Ladder.StrainFrame
import AffineCore.Gauge.Proofs.TimeRegularity.ClockSums
import AffineCore.Gauge.Proofs.TimeRegularity.CovectorLengthSizes
import AffineCore.Gauge.Framework.Ladder.ReadoutRun.Schedule

/-!
# Theorem A, part A1: the strain and the flow maps

Part A1 of Theorem A at a stage `m`: the strain below is `Π_m`-controlled up to order `Q_m - 1` with
size `Π_m`, the flow maps of layer `m` are bounded, and for any bound `K` the flow map and its
inverse are `Π_m`-controlled with size `K` (`StrainFrameControl.proof`). The input is the items of
Proposition 4.20 at stage `m`, and the constants are `StrainFrame.strainConst W A C'`. The flow map
solves `M' = D_below M` with `M M⁻¹ = id`.
-/

public section

noncomputable section
open Set
open scoped ContDiff
open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

open BoussinesqBlowup Ladders

namespace StrainFrameControl

/-- The factor `(1 - ε)⁻¹` that bounds a sum of scales by the last one. -/
@[expose] def thmAA1Ksigma (ε : ℝ) : ℝ := (1 - ε)⁻¹

/-- Under the facts of Lemma S the scales `σ_j` are nonnegative. -/
private theorem sigma_nonneg {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (j : ℕ) : 0 ≤ S.sigma j :=
  (ReadoutFacts.sigma_pos hS j).le

/-- `∑_{1 ≤ j < m} σ_j ≤ (1 - ε)⁻¹ σ_{m-1}`, from the scale separation of the schedule. -/
theorem sigma_sum (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hSF : ScheduleFacts W P ε N1 k S.sigma) (hS : ReadoutFacts W P ε N1 k S)
    (hε : ε < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ thmAA1Ksigma ε * S.sigma (m - 1) := by
  have hS1 := (hSF m (TimeRegularity.ClockSumsStatement.clockLaw_of_lemmaSFacts hS (m - 1))).1
  obtain ⟨_, _, _, _, hsum, _⟩ := hS1
  have hq : m - 1 + 1 ≤ m := by omega
  have h := (hsum (m - 1) hq).1
  rw [Nat.sub_add_cancel hm] at h
  have hsub : ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ ∑ p ∈ Finset.range m, S.sigma p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Finset.mem_range]
      exact (Finset.mem_Ico.mp hj).2
    · intro p _ _
      exact sigma_nonneg hS p
  have h1ε : 0 < 1 - ε := by linarith
  have hrange : ∑ p ∈ Finset.range m, S.sigma p ≤ (1 - ε)⁻¹ * S.sigma (m - 1) := by
    rw [← div_eq_inv_mul, le_div_iff₀ h1ε, mul_comm]
    exact h
  exact le_trans hsub hrange

/-- `σ_{m-1} ≤ Π_m` for `m ≥ 2`. -/
theorem sigma_le_gauge {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m : ℕ) (hm : 2 ≤ m) :
    S.sigma (m - 1) ≤ gaugePi P N1 m :=
  (hS.f.2.2 m hm).2.1

/-- The schedule bound `SchedS8` along the readout. -/
theorem S8 {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hSF : ScheduleFacts W P ε N1 k S.sigma)
    (m : ℕ) :
    SchedS8 W P ε N1 S.sigma (tiltAlong P N1 k S.sigma) (rateAlong P N1 k S.sigma)
      (steerRateAlong P N1 k) m :=
  (hSF m (TimeRegularity.ClockSumsStatement.clockLaw_of_lemmaSFacts hS (m - 1))).2.2.2.2.2.2.2.1

/-- The size budget `C_ψ + 2 C_W σ_{m-1} ≤ Π_m`. -/
theorem size_budget {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hSF : ScheduleFacts W P ε N1 k S.sigma)
    (m : ℕ) (hm : 1 ≤ m) : P.Cpsi + 2 * W.CW * S.sigma (m - 1) ≤ gaugePi P N1 m := by
  obtain ⟨h2, _, h1, _⟩ := S8 hS hSF m
  rcases lt_or_eq_of_le hm with hlt | heq
  · exact (h2 m (by omega) le_rfl).2.2.2.2.1
  · subst heq
    have h0 : S.sigma 0 = P.sigma0 := hS.d.2.2.2.2.1
    rw [show (1 : ℕ) - 1 = 0 from rfl, h0]
    exact (h1 le_rfl).2.1

/-- `1 ≤ Π_m`. -/
theorem gaugePi_one_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hSF : ScheduleFacts W P ε N1 k S.sigma)
    (m : ℕ) (hm : 1 ≤ m) : 1 ≤ gaugePi P N1 m := by
  obtain ⟨_, _, h1, hmono, _⟩ := S8 hS hSF m
  exact le_trans (h1 hm).2.2.1 (hmono m hm le_rfl)

/-- `[t_in(m), T*)` lies in `[0, T*)`. -/
theorem Ico_subset {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    Ico (S.tIn m) S.Tstar ⊆ Ico 0 S.Tstar :=
  Ico_subset_Ico_left (zero_le_one.trans (MasterRun.readout_one_le_tIn hS hm))

/-- `[t_in(m), T*)` lies in `[t_in(j), T*)` for `j ≤ m`. -/
theorem Ico_subset_Ico {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    Ico (S.tIn m) S.Tstar ⊆ Ico (S.tIn j) S.Tstar :=
  Ico_subset_Ico_left (TimeRegularity.SizesZ2Closed.tIn_mono hS hj hjm)

/-- The stirring angle is smooth on `[t_in(m), T*)`. -/
theorem psi_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ S.psi (Ico (S.tIn m) S.Tstar) :=
  hS.a.1.mono (Ico_subset hS hm)

/-- The stirring angle has derivative `ψ'` there. -/
theorem psi_hasDeriv {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    ∀ t ∈ Ico (S.tIn m) S.Tstar,
      HasDerivWithinAt S.psi (S.psidot t) (Ico (S.tIn m) S.Tstar) t :=
  fun t ht ↦ (hS.a.2.1 t (Ico_subset hS hm ht)).mono (Ico_subset hS hm)

/-- The ramps of the earlier layers `j < m` are `1` on `[t_in(m), T*)`. -/
theorem ramp_eq_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m j : ℕ) (hj : 1 ≤ j)
    (hjm : j + 1 ≤ m) : ∀ t ∈ Ico (S.tIn m) S.Tstar, S.ramp P N1 k j t = 1 := by
  intro t ht
  obtain ⟨hramp, hc⟩ := hS.c j hj
  obtain ⟨-, -, hstages, -⟩ := hS.b
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hstages j hj
  have hle : S.tIn (j + 1) ≤ t :=
    (TimeRegularity.SizesZ2Closed.tIn_mono hS (by omega) hjm).trans ht.1
  have htj : t ∈ S.Iwin j := ⟨by linarith, ht.2⟩
  exact (hc t htj).2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [← h₄] at hle; linarith)

/-- The flow map of layer `m` solves `M' = D_below M` on `[t_in(m), T*)`. -/
theorem frame_law {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    ∀ t ∈ Ico (S.tIn m) S.Tstar,
      HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t)) (Ico (S.tIn m) S.Tstar) t :=
  fun t ht ↦ ((hS.loop.1 m hm).2.1 t ht).1

/-- `M M⁻¹ = id` and `M⁻¹ M = id` on `[t_in(m), T*)`. -/
theorem frame_inv_id {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    ∀ t ∈ Ico (S.tIn m) S.Tstar,
      (S.M m t).comp (S.Minv m t) = ContinuousLinearMap.id ℝ R2 ∧
        (S.Minv m t).comp (S.M m t) = ContinuousLinearMap.id ℝ R2 :=
  fun t ht ↦ ⟨(hS.f.1 m hm t ht).1, (hS.f.1 m hm t ht).2.1⟩

/-- The flow maps of layer `m` have a bound `K ≥ 0` (`IsFrameBound`). -/
private theorem frame_bound {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ IsFrameBound S m K := by
  obtain ⟨-, hone, hgen⟩ := hS.f
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨1, zero_le_one, fun t ht ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hone t ht
    exact ⟨h1.le, h2.le⟩
  · refine ⟨max 0 (W.CK / S.sTilt P N1 k m), le_max_left _ _, fun t ht ↦ ?_⟩
    obtain ⟨h1, h2, -⟩ := (hgen m h).2.2 t ht
    exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _)⟩

end StrainFrameControl

open TimeRegularity.StrainFrameControl

open Letters in
/-- Part A1 of Theorem A at stage `m`, from the items of Proposition 4.20, with constants
`StrainFrame.strainConst W A C'`. -/
theorem StrainFrameControl.proof (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (h : StdHypS W P B ε N1 k S)
    (hSF : ScheduleFacts W P ε N1 k S.sigma) (hA : Valid A) (C' : ℕ → ℝ) (hC' : IsConstSeq C')
    (m : ℕ) (hm : 1 ≤ m) (hPi : PiItems W A P ε N1 k S C' m) :
    StrainFrameControl P N1 k S (StrainFrame.strainConst W A C') m := by
  have hLet_CW : 0 ≤ W.CW := by linarith [h.valid.CW_gt, h.valid.vbar_gt]
  have hLet_cUnit : 0 ≤ A.cUnit := hA.cUnit_pos.le
  have hLet_cQ : 0 ≤ A.cQ := hA.cQ_pos.le
  let C : ℕ → ℝ := StrainFrame.strainConst W A C'
  have hC : IsConstSeq C := StrainFrame.isConstSeq_piConstOf _
  have hC_strain : ∀ b : ℕ, 1 ≤ b →
      C' (b + 1) * A.cQ ^ (b + 1) + 2 * StrainFrame.shearConst W A C' b ≤ C b :=
    fun b hb ↦ StrainFrame.le_piConstOf
      (fun b ↦ C' (b + 1) * A.cQ ^ (b + 1) + 2 * StrainFrame.shearConst W A C' b) hb
  have hC_frame : ∀ b : ℕ, Dconst C b 0 ≤ C b := fun b ↦ StrainFrame.Dconst_le_piConstOf _ b
  have hS : ReadoutFacts W P ε N1 k S := h.facts
  have hε : ε ≤ 1 / 4 := h.eps_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hgauge1 : 1 ≤ gaugePi P N1 m := gaugePi_one_le hS hSF m hm
  have hgauge0 : 0 ≤ gaugePi P N1 m := zero_le_one.trans hgauge1
  have hC'0 : ∀ i, 0 ≤ C' i := fun i ↦ zero_le_one.trans (hC' i)
  have hCnn : ∀ i, 0 ≤ C i := fun i ↦ zero_le_one.trans (hC i)
  have hKsig : thmAA1Ksigma ε ≤ 2 := by
    unfold thmAA1Ksigma
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hsigsum : ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ 2 * S.sigma (m - 1) :=
    (sigma_sum W P ε N1 k S hSF hS (by linarith) m hm).trans
      (mul_le_mul_of_nonneg_right hKsig (sigma_nonneg hS _))
  have hsigsumPi : ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ 2 * gaugePi P N1 m := by
    rcases Nat.lt_or_ge m 2 with hm1 | hm2
    · have : m = 1 := by omega
      subst this
      simp only [Finset.Ico_self, Finset.sum_empty]
      linarith
    · exact hsigsum.trans (mul_le_mul_of_nonneg_left (sigma_le_gauge hS m hm2) zero_le_two)
  have hbudget : P.Cpsi + W.CW * ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ gaugePi P N1 m := by
    have h1 := size_budget hS hSF m hm
    have h2 : W.CW * ∑ j ∈ Finset.Ico 1 m, S.sigma j ≤ W.CW * (2 * S.sigma (m - 1)) :=
      mul_le_mul_of_nonneg_left hsigsum hLet_CW
    linarith
  have hD : IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar (S.Dbelow P N1 k m) (gaugePi P N1 m)
      (gaugePi P N1 m) := by
    refine StrainFrame.strainControl W A P N1 k S C' C m hm hPi.1 hPi.2.2.1 hPi.2.2.2.1
      (psi_smooth hS m hm) (psi_hasDeriv hS m hm) (fun t ht ↦ ?_)
      (fun j hj hjm ↦ ?_) (fun j hj hjm ↦ ramp_eq_one hS m j hj hjm) hC'0 hLet_CW
      hLet_cUnit hLet_cQ hgauge1 (fun j _ _ ↦ sigma_nonneg hS j) hsigsumPi hbudget (hC 0)
      (fun b hb _ ↦ hC_strain b hb)
    · exact hS.psidot_bound (Ico_subset hS hm ht)
    · exact (hS.junctions.1 j hj).2.2.2.2.2.mono
        (StrainFrameControl.Ico_subset_Ico hS hj (by omega))
  obtain ⟨K₀, _, hK₀⟩ := frame_bound hS m hm
  have hlt : S.tIn m < S.Tstar := by
    obtain ⟨h1, h2, h3, _, h5, _⟩ := hS.b.2.2.1 m hm
    linarith
  refine ⟨hD, ⟨K₀, hK₀⟩, fun K hK ↦ ?_⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (S.tIn m) ⟨le_rfl, hlt⟩).1
  have hQ : Q P m - 1 ≤ Q P m - 1 + 1 := Nat.le_succ _
  constructor
  · have hM := StrainFrame.frameControl hD (frame_law hS m hm)
        (fun t ht ↦ (hK t ht).1) hgauge0 hCnn
    exact IsPiControlled.piMono hM hQ (fun b _ ↦ hC_frame b) (fun b _ ↦ hCnn b) hgauge0 hK0 le_rfl
  · have hM := StrainFrame.frameInvControl hD (frame_law hS m hm)
        (frame_inv_id hS m hm)
      (fun t ht ↦ (hK t ht).2) hgauge0 hCnn
    exact IsPiControlled.piMono hM hQ (fun b _ ↦ hC_frame b) (fun b _ ↦ hCnn b) hgauge0 hK0 le_rfl

end AffineCore.TimeRegularity
