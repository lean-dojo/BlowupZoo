/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.OrderZero
import AffineCore.Skeleton.Framework.StageAnalysis.Facets

/-!
# Order zero size Z2: the covector lengths

For `2 ≤ q ≤ l`, the log length `ρ_q` is bounded by `max ρ_- ρ_+` and `|ζ_q|` lies in `[ζ_lo, ζ_hi]`
on the window of stage `l` (`SizesZ2Closed.proof`), from the facts of Lemma S.
-/

public section

noncomputable section
open Set

namespace AffineCore.TimeRegularity

namespace SizesZ2Closed

open AffineCore.StageAnalysis

/-- Planting times are monotone in the stage. -/
theorem tIn_mono {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {q l : ℕ} (hq : 1 ≤ q) (hql : q ≤ l) :
    S.tIn q ≤ S.tIn l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hql
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine (ih (by omega)).trans ?_
    rw [← add_assoc, ← hS.tB_eq_tIn_succ (m := q + d) (by omega)]
    linarith [hS.tIn_lt_tA (m := q + d) (by omega), hS.tA_lt_tOne (m := q + d) (by omega),
      hS.tOne_lt_tB (m := q + d) (by omega)]

/-- A time of stage `l` before its landing lies in the window of every earlier layer. -/
theorem mem_Iwin {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {q l : ℕ} (hq : 1 ≤ q) (hql : q ≤ l)
    {t : ℝ} (h1 : S.tIn l ≤ t) (h2 : t ≤ S.tB l) : t ∈ S.Iwin q :=
  ⟨(tIn_mono hS hq hql).trans h1, h2.trans_lt (hS.tB_lt_Tstar (hq.trans hql))⟩

/-- Z2 at stage `l` for valid windows, `ε < 1` and the facts of Lemma S. -/
theorem core {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hW : W.Valid) (hε : ε < 1) (hS : ReadoutFacts W P ε N1 k S) (l : ℕ) :
    SizesZ2 W ε S l := by
  refine ⟨fun q hq hql t ht ↦ ?_, fun hl t ht ↦ ?_⟩
  · have htI : t ∈ S.Iwin q := mem_Iwin hS (by omega) hql ht.1 ht.2
    obtain ⟨hlo, hhi⟩ := hS.zeta_window (by omega) htI
    have hz0 : 0 < ‖S.zeta q t‖ := hW.zetaLo_pos.trans_le hlo
    refine ⟨?_, hlo, hhi, inv_anti₀ hW.zetaLo_pos hlo⟩
    have h1 : Real.log W.zetaLo ≤ Real.log ‖S.zeta q t‖ := Real.log_le_log hW.zetaLo_pos hlo
    have h2 : Real.log ‖S.zeta q t‖ ≤ Real.log W.zetaHi := Real.log_le_log hz0 hhi
    rw [Real.norm_eq_abs]
    unfold SkeletonReadout.rho StageWindows.rhoMinus StageWindows.rhoPlus
    exact abs_le.2 ⟨by linarith [le_max_left (-Real.log W.zetaLo) (Real.log W.zetaHi)],
      h2.trans (le_max_right _ _)⟩
  · have hl1 : 1 ≤ l := by omega
    have htI : t ∈ S.Iwin l := mem_Iwin hS hl1 le_rfl
      (((hS.tIn_lt_tA hl1).le.trans (hS.tA_lt_tOne hl1).le).trans ht.1) ht.2
    have h1e : 1 - ε ≤ ‖S.zeta l t‖ := (hS.zeta_window_eps hl1 htI).1
    have hz0 : 0 < ‖S.zeta l t‖ := hW.zetaLo_pos.trans_le (hS.zeta_window hl1 htI).1
    unfold SkeletonReadout.rho
    rw [Real.exp_neg, Real.exp_log hz0]
    exact inv_anti₀ (by linarith) h1e

end SizesZ2Closed

/-- Z2 at every stage for every readout in standing. -/
theorem SizesZ2Closed.proof : SizesZ2Closed := fun _ _ _ _ _ _ _ _ ↦
  ⟨0, fun _ _ _ _ h l _ ↦ TimeRegularity.SizesZ2Closed.core h.valid
    (lt_of_le_of_lt ((h.eps_le.trans (min_le_left _ _)).trans (min_le_left _ _)) (by norm_num))
      h.facts l⟩

end AffineCore.TimeRegularity

end
