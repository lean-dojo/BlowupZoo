/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.AngleForm
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Gauge.Construction.TimeRegularity.TransferWindows
import AffineCore.Gauge.Proofs.TimeRegularity.CovectorLengthSizes
import AffineCore.Skeleton.Proofs.StageAnalysis.TiltRates

/-!
# Lemma 4.17 (iii): the log length of a covector

The log length `ρ_q = log |ζ_q|` has derivative `(1/2) ∑_{p<q} Ω_p sin(2 θ_{p,q})`, and `ρ_1 = 0` on
the window (`AngleFormLogLengthRateStatement.proof`). The earlier layers are fully ramped on the
window, so their ramps drop out of the identity of Lemma 4.1 (ii).
-/

public section

noncomputable section
open Set

open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

namespace AngleFormLogLengthRateStatement

open SkeletonReadout

/-- Under the facts of Lemma S, the ramp of an earlier layer `i < l` is `1` on the window of stage
`l`. -/
private theorem l417iii_ramp_eq_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {i l : ℕ} (hi : 1 ≤ i) (hil : i + 1 ≤ l)
    {t : ℝ} (ht : t ∈ S.Wwin l) : S.ramp P N1 k i t = 1 := by
  refine hS.ramp_eq_one hi (TransferAux.transfer_Wwin_subset_Iwin hS hi (by omega) ht) ?_
  have hsucc : S.tA i ≤ S.tIn (i + 1) := by
    rw [← hS.tB_eq_tIn_succ hi]
    exact ((hS.tA_lt_tOne hi).trans (hS.tOne_lt_tB hi)).le
  exact ((hS.ramp_inside_growth hi).trans hsucc).trans
      ((TimeRegularity.SizesZ2Closed.tIn_mono hS (by omega) hil).trans ht.1)

/-- On the window of stage `l`, the rate `rhoDotExpr` of layer `q ≤ l` is
`(1/2) ∑_{1 ≤ p < q} Ω_p sin(2 θ_{p,q})`. -/
private theorem l417iii_rhoDotExpr_eq {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {q l : ℕ} (hql : q ≤ l) {t : ℝ}
    (ht : t ∈ S.Wwin l) :
    S.rhoDotExpr P N1 k q t =
      (1 / 2) * ∑ p ∈ Finset.Ico 1 q, S.Omega p t * Real.sin (2 * S.thetaPair p q t) := by
  unfold rhoDotExpr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hp1, hpq⟩ := Finset.mem_Ico.1 hp
  rw [l417iii_ramp_eq_one hS hp1 (by omega) ht, Real.sin_two_mul]
  ring

/-- Part (iii) at stage `l`, from the facts of Lemma S and Lemma 4.1 (ii). -/
private theorem l417iii_main {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hii : TiltRates P N1 k S) {l : ℕ}
    (hl : 1 ≤ l) : AngleFormLogLengthRate S l := by
  refine ⟨fun q hq hql t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsub := TransferAux.transfer_Wwin_subset_Iwin hS hq hql
    have h := ((hii.1 q hq t (hsub ht)).1).mono hsub
    rwa [l417iii_rhoDotExpr_eq hS hql ht] at h
  · change Real.log ‖S.zeta 1 t‖ = 0
    rw [hS.zeta_one_unit (TransferAux.transfer_Wwin_subset_Iwin hS le_rfl hl ht), Real.log_one]

end AngleFormLogLengthRateStatement

/-- Lemma 4.17 (iii) for every readout in standing: the log lengths satisfy their equation on the
windows, and the first one vanishes. -/
theorem AngleFormLogLengthRateStatement.proof : AngleFormLogLengthRateStatement :=
  fun W P _B ε N1 k S h _l hl ↦
    TimeRegularity.AngleFormLogLengthRateStatement.l417iii_main h.facts
      (TiltRatesStatement.proof W P ε N1 k S h.valid h.admissible h.facts) hl

end AffineCore.TimeRegularity

end
