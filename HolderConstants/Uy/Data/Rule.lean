/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The rule of the outer walks of the windows of `C₄(τ)` near `m = 1`

The constant `C₄(τ)` of the estimate of `u_y` in `y` (Part I, Lemma 3.5) is bounded near `m = 1` on
windows `[m_j, m_{j+1}]` by `C_out(m_j)`, `C_in` and the bound near `m = 1` of `C_{mid,1}`
(`shearVerticalTerm_le_of_window_near_one`). Each `C_out(m_j)` comes from the outer walk
`shearOuterWalkFrom` from `m_j`, with the slabs of the ratio `shearCellRatio = 1/16` on the mesh
`shearNextHeight shearCellRatio` from the bottom height `a_j` to `R = (2^20)²`; the nodes were
chosen by the interpreter, each window as long as the check passes on a grid of `10^-6`.
-/

@[expose] public section

namespace HolderConstants

/-- The node `m1 = 1001/1000` of the windows of `C₄(τ)` near `m = 1`: the windows `[m_j, m_{j+1}]`,
`j = 1, ..., 4`, cover `[1.001, 1338749/1000000]`. -/
def uyNode1 : ℚ :=
  json_data% (include_str "Rule.json") "uyNode1"

/-- The node `m2 = 511273/500000` of the windows of `C₄(τ)` near `m = 1`. -/
def uyNode2 : ℚ :=
  json_data% (include_str "Rule.json") "uyNode2"

/-- The node `m3 = 561463/500000` of the windows of `C₄(τ)` near `m = 1`. -/
def uyNode3 : ℚ :=
  json_data% (include_str "Rule.json") "uyNode3"

/-- The node `m4 = 25257/20000` of the windows of `C₄(τ)` near `m = 1`. -/
def uyNode4 : ℚ :=
  json_data% (include_str "Rule.json") "uyNode4"

/-- The node `m5 = 1338749/1000000` of the windows of `C₄(τ)` near `m = 1`. -/
def uyNode5 : ℚ :=
  json_data% (include_str "Rule.json") "uyNode5"

/-- The bottom height `999999/1000000000` of the outer walk from `m1`: below it the column density
vanishes for `p > m1` (`a² + 1 ≤ m1²` and `0 ≤ shearQuartic m1 a`). -/
def uyBottom1 : ℚ :=
  json_data% (include_str "Rule.json") "uyBottom1"

/-- The bottom height `56351/2500000` of the outer walk from `m2`: below it the column density
vanishes for `p > m2` (`a² + 1 ≤ m2²` and `0 ≤ shearQuartic m2 a`). -/
def uyBottom2 : ℚ :=
  json_data% (include_str "Rule.json") "uyBottom2"

/-- The bottom height `12211783/100000000` of the outer walk from `m3`: below it the column density
vanishes for `p > m3` (`a² + 1 ≤ m3²` and `0 ≤ shearQuartic m3 a`). -/
def uyBottom3 : ℚ :=
  json_data% (include_str "Rule.json") "uyBottom3"

/-- The bottom height `256274831/1000000000` of the outer walk from `m4`: below it the column
density vanishes for `p > m4` (`a² + 1 ≤ m4²` and `0 ≤ shearQuartic m4 a`). -/
def uyBottom4 : ℚ :=
  json_data% (include_str "Rule.json") "uyBottom4"

end HolderConstants
