/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The rule of the outer walks of the windows of `C₄(τ)` for `m ≥ 1.338749`

The constant `C₄(τ)` of the estimate of `u_y` in `y` (Part I, Lemma 3.5) is bounded for
`m ≥ 1.338749` on windows `[m_j, m_{j+1}]` and the last window `m ≥ m4` by `C_out(m_j)`, `C_in` and
the closed column bounds of `C_{mid,1}` (`shearVerticalWindowCost_le_columns`,
`shearVerticalTailCost_le_columns`). Each `C_out(m_j)` comes from the outer walk
`shearOuterWalkFrom` from `m_j`, with the slabs of the ratio `shearCellRatio = 1/16` on the mesh
`shearNextHeight shearCellRatio` from the bottom height `a_j` to `R = (2^20)²`; the nodes were
chosen in floats, with a margin of at least 0.06 in `C₄(τ)/π`. The first node `m1 = 1338749/1000000`
is `uyNode5`, the last node of the windows near `m = 1` (`HolderConstants.Uy.Data.Rule`); the
windows `[m_j, m_{j+1}]`, `j = 1, 2, 3`, and the last window `m ≥ m4` cover `m ≥ m1`.
-/

@[expose] public section

namespace HolderConstants

/-- The node `m2 = 2` of the windows of `C₄(τ)` for `m ≥ 1338749/1000000`. -/
def uyFarNode2 : ℚ :=
  json_data% (include_str "Rule.json") "uyFarNode2"

/-- The node `m3 = 4` of the windows of `C₄(τ)` for `m ≥ 1338749/1000000`. -/
def uyFarNode3 : ℚ :=
  json_data% (include_str "Rule.json") "uyFarNode3"

/-- The node `m4 = 20` of the windows of `C₄(τ)` for `m ≥ 1338749/1000000`. -/
def uyFarNode4 : ℚ :=
  json_data% (include_str "Rule.json") "uyFarNode4"

/-- The bottom height `163034067/500000000` of the outer walk from `m1`: below it the column density
vanishes for `p > m1` (`a² + 1 ≤ m1²` and `0 ≤ shearQuartic m1 a`). -/
def uyFarBottom1 : ℚ :=
  json_data% (include_str "Rule.json") "uyFarBottom1"

/-- The bottom height `17170139/20000000` of the outer walk from `m2`: below it the column density
vanishes for `p > m2` (`a² + 1 ≤ m2²` and `0 ≤ shearQuartic m2 a`). -/
def uyFarBottom2 : ℚ :=
  json_data% (include_str "Rule.json") "uyFarBottom2"

/-- The bottom height `2163973921/1000000000` of the outer walk from `m3`: below it the column
density vanishes for `p > m3` (`a² + 1 ≤ m3²` and `0 ≤ shearQuartic m3 a`). -/
def uyFarBottom3 : ℚ :=
  json_data% (include_str "Rule.json") "uyFarBottom3"

/-- The bottom height `575906443/50000000` of the outer walk from `m4`: below it the column density
vanishes for `p > m4` (`a² + 1 ≤ m4²` and `0 ≤ shearQuartic m4 a`). -/
def uyFarBottom4 : ℚ :=
  json_data% (include_str "Rule.json") "uyFarBottom4"

end HolderConstants
