/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Floor

/-!
# The rule of the cells of `C₂`

The chain of blocks of the constant `C₂` walks PDEAtlas's cells `crossCell w w'` from
`w = 2^-16` to `w = 2^16` (the integral of `F = crossIntegrand` over `(w², w'²]`). The rule
`crossNext` gives the next end of a cell: `w (1 + 2^-14)` for `1/16 ≤ w < 4`, where the windows of
the authors' table of `C_y` have the least reserve, and `w (1 + 2^-12)` elsewhere, rounded up to a
multiple of `2^-40`. The rule, the bounds `2^-16` and `2^16` of the parts of the integral near `0`
and near infinity and the number of cells that a block may walk are the data of the chain; the
kernel checks every block in `HolderConstants.Cross.Steps`.
-/

@[expose] public section

namespace HolderConstants

/-- The next end of a cell of `C₂` from `w`: `⌈w (1 + 2^-κ) 2^40⌉ / 2^40`, with `κ = 14` for
`1/16 ≤ w < 4` and `κ = 12` elsewhere. -/
def crossNext (w : ℚ) : ℚ :=
  let κ : ℕ := if 1 / 16 ≤ w ∧ w < 4 then 14 else 12
  (⌈w * (1 + 1 / 2 ^ κ) * 2 ^ 40⌉ : ℚ) / 2 ^ 40

/-- The number of cells that a block of `C₂` may walk. -/
def crossFuel : ℕ :=
  json_data% (include_str "Rule.json") "crossFuel"

/-- The end `r = 2^-16` of the part `(0, r²]` of the integral of `C₂` near `0`, where PDEAtlas
bounds the integral by `2 r`. -/
def crossHeadRoot : ℚ :=
  json_data% (include_str "Rule.json") "crossHeadRoot"

/-- The end `R = 2^16` of the part `(R², ∞)` of the integral of `C₂` near infinity, where
PDEAtlas bounds the integral by `2/R`. -/
def crossTailRoot : ℚ :=
  json_data% (include_str "Rule.json") "crossTailRoot"

end HolderConstants
