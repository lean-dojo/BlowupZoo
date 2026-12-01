/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramNodes
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Determinant.ResidualGramNodes -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The stored bounds of the defect ratios

For every node `i ≤ 1806` the slot `i` of `defRatioLit` stores `ρ_i` with
`|d_i| / τ_i ≤ ρ_i / 2^70`, computed during elaboration from the rational bounds `defRatioLo`,
`defRatioHi` of the stored words (`defRatioCeil`). The kernel checks both bounds against the
stored value and the bound `S_{1806-i} / τ_i ≤ 101/100` of the mixed weights
(`defRatio_check`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored bounds `ρ_i` of the defect ratios, in slots of `64` bits. -/
def defRatioLit : ℕ := nat_literal% (packSlots 64 1807 defRatioCeil)

/-- The stored bound `ρ_i` of `2^70 |d_i| / τ_i`. -/
def defRatio (i : ℕ) : ℕ := slot 64 i defRatioLit

/-- Every stored defect-ratio bound controls both rational endpoints in magnitude at scale `2^-70`;
the same check bounds the mixed sine-weight ratio by `101/100` at all 1,807 nodes. -/
theorem defRatio_check : ∀ i : Fin 1807,
    defRatioHi i ≤ (defRatio i : ℚ) / ((2 ^ 70 : ℕ) : ℚ) ∧
      -((defRatio i : ℚ) / ((2 ^ 70 : ℕ) : ℚ)) ≤ defRatioLo i ∧ sinTauHi i ≤ 101 / 100 := by
  cega [batch := 64]

end NavierStokes.Nonuniqueness.Determinant
