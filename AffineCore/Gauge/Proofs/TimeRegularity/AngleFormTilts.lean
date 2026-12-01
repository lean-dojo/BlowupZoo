/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.MeanValue

public import AffineCore.Gauge.Statement.TimeRegularity.AngleForm
import AffineCore.Skeleton.Statement.StdHypS
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Gauge.Proofs.TimeRegularity.CovectorLengthSizes
import AffineCore.Skeleton.Proofs.StageAnalysis.CovectorTransport
import AffineCore.Skeleton.Proofs.StageAnalysis.TiltRates
import AffineCore.Skeleton.Proofs.StageAnalysis.PolarLaws
import AffineCore.Skeleton.Proofs.StageAnalysis.FeedbackForms
import AffineCore.Skeleton.Proofs.StageAnalysis.WedgeConservation
import AffineCore.Skeleton.Proofs.StageAnalysis.RelTiltLaws

/-!
# Lemma 4.17 (vi): the tilts follow their prescriptions

The tilt of layer `l - 1` is zero during growth and at `t_a`, it obeys the blend equation with
forcing `Fblend` during the blend, and during the steer the tilt of layer `l` is the `arcsin` of the
prescription `Zsteer e^(-ρ_l)`. At the first stage the stirring angle is zero through growth and
blend, and at the second stage it is `s_*` with the first layer flat and still
(`AngleFormTiltsStatement.proof`).
-/

public section

noncomputable section
open Set Real
open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

namespace AngleFormTiltsStatement

open BoussinesqBlowup

/-- Under the facts of Lemma S, the times of stage `m` are ordered:
`t_in < t_a < t_1 < t_b = t_in(m+1)` and `t_b < T*`. -/
private theorem v17_times {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1) ∧
      S.tB m < S.Tstar := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hS.times_chain hm
  exact ⟨h1, h2, h3, h4, h5⟩

/-- On its window the covector of layer `j` is in polar form: `(ζ_j)₀ = |ζ_j| sin φ_j` with
`|φ_j| < π/2` and `|ζ_j| > 0`, and `|ζ_1| = 1`. -/
private theorem v17_polar {W : StageWindows} (hW : W.Valid) {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ S.Iwin j) :
    (S.zeta j t) 0 = ‖S.zeta j t‖ * Real.sin (S.phi j t) ∧ |S.phi j t| < π / 2 ∧ 0 < ‖S.zeta j t‖ ∧
      (j = 1 → ‖S.zeta j t‖ = 1) := by
  obtain ⟨h1, h2⟩ := hS.zeta_polar hj ht
  refine ⟨?_, h2, hW.zetaLo_pos.trans_le (hS.zeta_window hj ht).1, fun hj1 ↦ ?_⟩
  swap
  · subst hj1; exact hS.zeta_one_unit ht
  have e0 := congrArg (fun v : R2 ↦ v 0) h1
  simp only [] at e0
  rw [e0]
  simp [(Mat2.unitAt_coord (S.phi j t)).1]

/-- The angle of a covector is `φ_j = arcsin((ζ_j)₀ e^(-ρ_j))`. -/
private theorem v17_arcsin {W : StageWindows} (hW : W.Valid) {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ S.Iwin j) :
    S.phi j t = Real.arcsin ((S.zeta j t) 0 * Real.exp (-(S.rho j t))) := by
  obtain ⟨h0, hφ, hpos, -⟩ := v17_polar hW hS hj ht
  have hb := abs_lt.1 hφ
  have e : (S.zeta j t) 0 * Real.exp (-(S.rho j t)) = Real.sin (S.phi j t) := by
    rw [h0]; unfold SkeletonReadout.rho; rw [Real.exp_neg, Real.exp_log hpos]; field_simp
  rw [e, Real.arcsin_sin hb.1.le hb.2.le]

/-- Part (vi) at a stage `l ≥ 2`, from Lemma 4.1 (iv), (vi): the four tilt statements in growth, at
`t_a`, in the blend and in the steer. -/
private theorem v17_general {W : StageWindows} (hW : W.Valid) {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (h4 : FeedbackForms P N1 k S)
    (h6 : RelTiltLaws P N1 k S)
    {l : ℕ} (hl : 2 ≤ l) :
    (∀ t ∈ S.Gwin l, S.phi (l - 1) t = 0) ∧
      S.phi (l - 1) (S.tA l) = 0 ∧
        (∀ t ∈ S.Blwin l,
            HasDerivWithinAt (S.phi (l - 1))
              (-(S.etaBlend P N1 k l t) * S.Omega (l - 1) t *
                    (Real.sin (S.vartheta l t) / Real.cos (S.phi l t)) *
                    Real.sin (S.phi (l - 1) t) +
                  S.Fblend P N1 k l t)
              (S.Blwin l) t) ∧
          ∀ t ∈ S.Swin l, S.phi l t =
            Real.arcsin (S.Zsteer P N1 k l t * Real.exp (-(S.rho l t))) := by
  have hl1 : 1 ≤ l := by omega
  obtain ⟨hIA, hA1, h1B, -, hBT⟩ := v17_times hS hl1
  have hprev := v17_times hS (m := l - 1) (by omega)
  rw [Nat.sub_add_cancel hl1] at hprev
  obtain ⟨-, -, -, hBI, -⟩ := hprev
  have hG : ∀ t ∈ S.Gwin l, S.phi (l - 1) t = 0 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    have hd : t ∈ Icc (S.tB (l - 1)) (S.tA (l - 1 + 1)) := by grind
    have htI : t ∈ S.Iwin (l - 1) :=
      TimeRegularity.SizesZ2Closed.mem_Iwin hS (by omega) (by omega) ht1
        ((ht2.trans hA1.le).trans h1B.le)
    exact hS.phi_eq_zero_of_zeta_zero hW (by omega) htI (hS.hold_zero (by omega) hd).2
  refine ⟨hG, hG _ ⟨hIA.le, le_rfl⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨ht1, ht2⟩ := ht
    have hsub : S.Blwin l ⊆ S.Iwin l := fun x hx ↦
      ⟨hIA.le.trans hx.1, (hx.2.trans h1B.le).trans_lt hBT⟩
    exact (((h6 l hl).2 t ⟨ht1, ht2⟩).mono hsub).congr_deriv (by ring)
  · obtain ⟨ht1, ht2⟩ := ht
    have htI : t ∈ S.Iwin l := ⟨(hIA.le.trans hA1.le).trans ht1, ht2.trans_lt hBT⟩
    rw [← h4.2 l hl1 t ⟨ht1, ht2⟩]
    exact v17_arcsin hW hS hl1 htI

/-- The first stage: `ψ = 0` through growth and blend, and in the steer `φ_1 = arcsin(Zsteer)`. -/
private theorem v17_stage_one {W : StageWindows} (hW : W.Valid) {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (h4 : FeedbackForms P N1 k S) :
    (∀ t ∈ S.Gwin 1 ∪ S.Blwin 1, S.psi t = 0) ∧
      ∀ t ∈ S.Swin 1, S.phi 1 t = Real.arcsin (S.Zsteer P N1 k 1 t) := by
  obtain ⟨hIA, hA1, _, -, hBT⟩ := v17_times hS (m := 1) le_rfl
  have h11 : S.tIn 1 = 1 := hS.tIn_one
  refine ⟨fun t ht ↦ hS.psi_zero_early ?_, fun t ht ↦ ?_⟩
  · rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · exact ⟨by linarith, ht2.trans hA1.le⟩
    · exact ⟨by linarith, ht2⟩
  · obtain ⟨ht1, ht2⟩ := ht
    have htI : t ∈ S.Iwin 1 := ⟨(hIA.le.trans hA1.le).trans ht1, ht2.trans_lt hBT⟩
    have h := v17_arcsin hW hS le_rfl htI
    have hone : ‖S.zeta 1 t‖ = 1 := (v17_polar hW hS le_rfl htI).2.2.2 rfl
    rw [h4.2 1 le_rfl t ⟨ht1, ht2⟩] at h
    rw [h]; unfold SkeletonReadout.rho; rw [hone, Real.log_one, neg_zero, Real.exp_zero, mul_one]

/-- The second stage: during growth and blend `ψ = s_*`, `φ_1 = 0` and `Ω_1 = 0`. -/
private theorem v17_stage_two {W : StageWindows} (hW : W.Valid) {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) :
    ∀ t ∈ S.Gwin 2 ∪ S.Blwin 2, S.psi t = P.sStar ∧ S.phi 1 t = 0 ∧ S.Omega 1 t = 0 := by
  obtain ⟨hIA, hA1, h1B, -, _⟩ := v17_times hS (m := 2) (by norm_num)
  obtain ⟨-, -, -, h12, -⟩ := v17_times hS (m := 1) le_rfl
  have he9 : ∀ t ∈ Icc (S.tB 1) (S.tOne 2), S.psi t = P.sStar := fun t ht ↦ hS.psi_eq_sStar ht
  have hI : ∀ x, S.tIn 2 ≤ x → x ≤ S.tOne 2 → x ∈ S.Iwin 1 := fun x hx1 hx2 ↦
    TimeRegularity.SizesZ2Closed.mem_Iwin hS le_rfl (by norm_num) hx1 (hx2.trans h1B.le)
  have hpsi : ∀ x, S.tIn 2 ≤ x → x ≤ S.tOne 2 → S.psi x = P.sStar := fun x hx1 hx2 ↦
    he9 x ⟨by rw [h12]; exact hx1, hx2⟩
  have hphi : ∀ x, S.tIn 2 ≤ x → x ≤ S.tOne 2 → S.phi 1 x = 0 := by
    intro x hx1 hx2
    have h := hS.theta01 (hI x hx1 hx2)
    unfold SkeletonReadout.thetaPair SkeletonReadout.tilt at h
    simp only [one_ne_zero, ite_false, ite_true] at h
    rw [hpsi x hx1 hx2] at h
    linarith
  have hder : ∀ x, S.tIn 2 ≤ x → x ≤ S.tOne 2 → HasDerivWithinAt (S.Omega 1) 0 (S.Iwin 1) x := by
    intro x hx1 hx2
    have hxI := hI x hx1 hx2
    have h := (hS.amplitude_law le_rfl hxI).2
    refine h.congr_deriv ?_
    obtain ⟨h0, -⟩ := v17_polar hW hS le_rfl hxI
    unfold SkeletonReadout.bcoef
    rw [h0, hphi x hx1 hx2, Real.sin_zero, mul_zero, mul_zero, zero_mul]
  have hcont : ContinuousOn (S.Omega 1) (Icc (S.tIn 2) (S.tOne 2)) := fun x hx ↦
    ((hder x hx.1 hx.2).continuousWithinAt).mono fun y hy ↦ hI y hy.1 hy.2
  have hconst := constant_of_has_deriv_right_zero hcont fun x hx ↦
    (hder x hx.1 hx.2.le).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Ico_mem_nhdsGE (hI x hx.1 hx.2.le).2) (Set.Ico_subset_Ico_left (hI x hx.1 hx.2.le).1))
  have hOm0 : S.Omega 1 (S.tIn 2) = 0 := by rw [← h12]; exact hS.landing_zero le_rfl
  intro t ht
  have hb : S.tIn 2 ≤ t ∧ t ≤ S.tOne 2 := by
    rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · exact ⟨ht1, ht2.trans hA1.le⟩
    · exact ⟨hIA.le.trans ht1, ht2⟩
  exact ⟨hpsi t hb.1 hb.2, hphi t hb.1 hb.2, (hconst t hb).trans hOm0⟩

/-- Part (vi) at every stage `l`, combining the first, second and general stages. -/
private theorem v17_main {W : StageWindows} (hW : W.Valid) {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (h4 : FeedbackForms P N1 k S)
    (h6 : RelTiltLaws P N1 k S)
    (l : ℕ) : AngleFormTilts P N1 k S l := by
  refine ⟨fun hl ↦ v17_general hW hS h4 h6 hl, fun hl ↦ ?_, fun hl ↦ ?_⟩
  · subst hl; exact v17_stage_one hW hS h4
  · subst hl; exact v17_stage_two hW hS

end AngleFormTiltsStatement

/-- Lemma 4.17 (vi) for every readout in standing: the tilts satisfy their equations at the first,
the second and every later stage. -/
theorem AngleFormTiltsStatement.proof : AngleFormTiltsStatement :=
  fun W P _ ε N1 k S h l _ ↦
    have hW := h.valid
    have hP := h.admissible
    have hS : ReadoutFacts W P ε N1 k S := h.facts
    have h4 := FeedbackFormsStatement.proof W P ε N1 k S hW hP hS
    TimeRegularity.AngleFormTiltsStatement.v17_main hW hS h4
      (RelTiltLawsStatement.proof W P ε N1 k S hW hP hS
        (CovectorTransportStatement.proof W P ε N1 k S hW hP hS)
        (TiltRatesStatement.proof W P ε N1 k S hW hP hS)
        (PolarLawsStatement.proof W P ε N1 k S hW hP hS) h4
        (WedgeConservationStatement.proof W P ε N1 k S hW hP hS)) l

end AffineCore.TimeRegularity

end
