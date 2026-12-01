/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualRowBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeDecode

/-!
# The decoded reduced pressure rows against the exact series

Under the guards of a field, the decoded coefficient `nodeY` of the reduced pressure row `k` is
`yVal` of the spread series `14 + k` (`nodeY_eq`), so the decoded rows are within their `ℓ¹`
bound of the exact series (`sum_abs_nodeY_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset ResidualRows

variable {st pst : ℕ → ℕ} {a j k : ℕ}

/-- Under the guards of a field the decoded coefficient `nodeY` of the reduced pressure
row `k` is `yVal` of the spread series `14 + k`. -/
theorem nodeY_eq (hg : residualRows.fieldGuards st pst a j = true) (hk : k < 2) {t : ℕ}
    (ht : t < 300) :
    nodeY st j a k t = residualRows.yVal (residualRows.fieldSAt st a j (14 + k)) t := by
  obtain ⟨hfs, hslot⟩ := pressSeries_facts st pst j hg hk
  obtain ⟨-, hs⟩ := slot_pressYOf residualRows residualRows_rParamSpec
    residualRows_prParamSpec hfs hslot
  unfold nodeY
  change (slot 168 t (residualRows.pressYOf (residualRows.fieldSAt st a j (14 + k))) : ℤ) -
    2 ^ 55 = _
  rw [show (168 : ℕ) = residualRows.Wp from rfl, hs t ht]
  change _ + (2 : ℤ) ^ 55 - 2 ^ 55 = _
  ring

variable {H δ : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ}

/-- **The decoded reduced pressure rows in `ℓ¹`.** -/
theorem sum_abs_nodeY_sub_le (hg : residualRows.fieldGuards st pst a j = true)
    (hS : residualKernel.SeriesSpec st a j (14 + k)) (hk : k < 2)
    (hH : ∀ v < 15, ∀ l < 150,
      |(residualKernel.stageVal st a v l : ℝ) - 2 ^ 99 * H v l| ≤ δ v l)
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) :
    ∑ t ∈ range 300, |(nodeY st j a k t : ℝ) - 2 ^ 48 * seriesEx H κ (14 + k) t| ≤
      150 + seriesErrL1 H δ κ ε (14 + k) / 2 ^ 52 := by
  rw [sum_congr rfl fun t ht ↦ by rw [nodeY_eq hg hk (mem_range.mp ht)]]
  exact sum_abs_yVal_sub_le hS hk hH hκ

end NavierStokes.Nonuniqueness.Determinant
