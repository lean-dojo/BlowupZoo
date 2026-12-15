/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The four ranges of `B` of the chains of `v_x`

The residual of the constant `C₁(τ)` of the estimate of `v_x` (Part I, Lemma 3.4) is bounded on
four ranges of `B`, each with its own chain of slabs: the parameter `κ` of the line defect and the
edge bound `E` of each range, where PDEAtlas bounds the edge cost `E(B)` at `B = 4, 6, 8` and
shows `E(B) = 0` for `B ≥ 10`.
-/

@[expose] public section

namespace HolderConstants

/-- The parameters `(κ, E)` of the chain 1 of `v_x`, for `B ≤ 6`: the line defect `D_κ` and
the edge bound `E ≥ E(4)`. -/
def residualCase₁ : ℚ × ℚ :=
  json_data% (include_str "Cases.json") "residualCase₁"

/-- The parameters `(κ, E)` of the chain 2 of `v_x`, for `6 < B ≤ 8`: the line defect `D_κ` and
the edge bound `E ≥ E(6)`. -/
def residualCase₂ : ℚ × ℚ :=
  json_data% (include_str "Cases.json") "residualCase₂"

/-- The parameters `(κ, E)` of the chain 3 of `v_x`, for `8 < B ≤ 10`: the line defect `D_κ` and
the edge bound `E ≥ E(8)`. -/
def residualCase₃ : ℚ × ℚ :=
  json_data% (include_str "Cases.json") "residualCase₃"

/-- The parameters `(κ, E)` of the chain 4 of `v_x`, for `B > 10`: the line defect `D_κ` and
the edge bound `E = E(B) = 0`. -/
def residualCase₄ : ℚ × ℚ :=
  json_data% (include_str "Cases.json") "residualCase₄"

end HolderConstants
