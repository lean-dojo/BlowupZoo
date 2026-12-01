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
import AffineCore.Gauge.Proofs.TimeRegularity.CovectorLengthSizes

/-!
# Order zero size Z8: the gradient amplitudes

The gradient amplitude of each landed layer `q < l` stays within relative error `ε` of `σ_q²`
(`SizesZ8Closed.proof`), from the facts of Lemma S.
-/

public section

noncomputable section
open Set

namespace AffineCore.TimeRegularity

namespace SizesZ8Closed

open AffineCore.StageAnalysis

/-- Z8 at stage `l` from the facts of Lemma S. -/
private theorem core {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (l : ℕ) : SizesZ8 P ε N1 S l := by
  intro q hq hql
  have hd := hS.d.2.2.2.1 q hq
  refine ⟨fun t ht ↦ hS.A_over_sigma_sq hq ⟨?_, ht.2.trans_lt (hS.tB_lt_Tstar (by omega))⟩,
    hd.2.2.1, hd.2.2.2.1⟩
  exact ((hS.tB_eq_tIn_succ hq).le.trans
      (TimeRegularity.SizesZ2Closed.tIn_mono hS (by omega) hql)).trans ht.1

end SizesZ8Closed

/-- Z8 at every stage for every readout in standing. -/
theorem SizesZ8Closed.proof : SizesZ8Closed := fun _ _ _ _ _ _ _ _ ↦
  ⟨0, fun _ _ _ _ h l _ ↦ TimeRegularity.SizesZ8Closed.core h.facts l⟩

end AffineCore.TimeRegularity

end
