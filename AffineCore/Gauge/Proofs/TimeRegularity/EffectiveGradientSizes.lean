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
import AffineCore.Gauge.Construction.TimeRegularity.TransferWindows

/-!
# Order zero size Z9: the effective gradients

The effective gradient `calG_q` of every stage `q ≤ l` is positive and at most `(1 + ε)` times its
unit `σ_{q-1} Γ_q` (`SizesZ9Closed.proof`), from the facts of Lemma S.
-/

public section

noncomputable section
open Set

namespace AffineCore.TimeRegularity


open AffineCore.StageAnalysis

namespace SizesZ9Closed

/-- If planting times increase step by step, they are monotone. -/
theorem tIn_le (S : SkeletonReadout)
    (hstep : ∀ m : ℕ, 1 ≤ m → S.tIn m ≤ S.tIn (m + 1)) (q l : ℕ) (hq : 1 ≤ q) (hql : q ≤ l) :
    S.tIn q ≤ S.tIn l := by
  induction l, hql using Nat.le_induction with
  | base => exact le_rfl
  | succ n hqn ih => exact ih.trans (hstep n (hq.trans hqn))

/-- Z9 at stage `l` from the facts of Lemma S. -/
theorem core {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (l : ℕ) : SizesZ9 P ε N1 k S l := by
  intro q hq hql t ht
  have htI : t ∈ S.Iwin q := TransferAux.transfer_Wwin_subset_Iwin hS hq hql ht
  obtain ⟨hpos, hle, hone, -⟩ := hS.e.2.2.2.2.2.2.2.2.2.2 q hq t htI
  refine ⟨hpos, hle, fun h1 ↦ ?_⟩
  rw [hone h1]
  subst h1
  rfl

end SizesZ9Closed

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
open TimeRegularity.SizesZ9Closed in
/-- Z9 at every stage for every readout in standing. -/
theorem SizesZ9Closed.proof : SizesZ9Closed := by
  first
    | exact fun W P B ε _ _ _ _ ↦
        ⟨0, fun N1 _ k S h l _ ↦
          have hS : ReadoutFacts W P ε N1 k S := StdHypS.facts h
          core hS l⟩
    | exact fun W P B ε N1 k S h l hl ↦
        have hS : LemmaSFacts W P ε N1 k S := StdHypS.facts h
        core hS l

end AffineCore.TimeRegularity

end
