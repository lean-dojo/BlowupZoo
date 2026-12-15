/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HolderConstants.Cross.Data.Nodes1
public import HolderConstants.Cross.Data.Nodes2
public import HolderConstants.Cross.Data.Nodes3
public import HolderConstants.Cross.Data.Nodes4
public import HolderConstants.Cross.Data.Rule
public import HolderConstants.Cross.Data.Top
public import HolderConstants.Cross.Data.Windows1
public import HolderConstants.Cross.Data.Windows2
public import HolderConstants.Cross.Data.Windows3
public import HolderConstants.Cross.Data.Windows4
public import HolderConstants.Cross.Data.Windows5
public import HolderConstants.Cross.Data.Windows6
public import HolderConstants.Strain.Chain
public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.StrainCrossChains

/-!
# The chain of blocks and the table of `C_y` of `u_x`

## Main definitions

* `crossStep`: PDEAtlas's walk `crossBlock` of the cells of `C₂` by the rule `crossNext`.
* `crossChain`: the chain of blocks of `C₂`, the row `((2^-16)², 0)`, then the rows of
  `crossNodes`.
* `crossWindows`: the windows `(a_(j+1), (y_j, S))` of the authors' table of `(τ/2) C₁ + C₂`, with
  the sum `S` of `strainChain` at `a_(j+1)`.
* `crossTopWindows`: the bound `4.26` of `√2 ∫ F` of Lemma 3.3 at the end `(2^16)²` of the chain.
* `strainInfWindows`, `crossInfWindows`: the entry of the table for `b = ∞` at the ends of
  `strainChain` and `crossChain`.
* `strainSumCap`, `crossCap`, `crossTopCap`, `crossInfCap`: the checks of a window at a row of
  `strainChain` (the sum of the window is the sum of the row) and of `crossChain`.
-/

@[expose] public section

open IncompressibleFlow.SharpHolder

namespace HolderConstants

/-- PDEAtlas's walk of the cells of `C₂` from `√l` to `√u` by the rule `crossNext`. -/
def crossStep : ℚ → ℚ → Option ℤ := crossBlock crossNext crossFuel

/-- The rows `(p_m, S_m)`, `m ≥ 1`, of the chain of blocks of `C₂`. -/
def crossNodes : List (ℚ × ℤ) := crossNodes₁ ++ crossNodes₂ ++ crossNodes₃ ++ crossNodes₄

/-- The chain of blocks of `C₂`: the row `((2^-16)², 0)`, then the rows `crossNodes`. -/
def crossChain : List (ℚ × ℤ) := (crossHeadRoot ^ 2, 0) :: crossNodes

/-- The windows `(a_(j+1), (y_j, S))` of the authors' table of `(τ/2) C₁(b) + C₂(b)`. -/
def crossWindows : List (ℚ × (ℚ × ℤ)) :=
  crossWindows₁ ++ crossWindows₂ ++ crossWindows₃ ++ crossWindows₄ ++ crossWindows₅ ++
    crossWindows₆

/-- The bound `4.26` of `√2 ∫_0^∞ F` of Part I, Lemma 3.3, as a window at the end `(2^16)²` of the
chain. -/
def crossTopWindows : List (ℚ × ℚ) := [(crossTailRoot ^ 2, uxY)]

/-- The entry of the authors' table of `C_y` for `b = ∞`, as a window at the end `2^30` of
`strainChain`. -/
def strainInfWindows : List (ℚ × (ℚ × ℤ)) := [(strainWalkEnd, crossWindowInf)]

/-- The entry of the authors' table of `C_y` for `b = ∞`, as a window at the end `(2^16)²` of
`crossChain`. -/
def crossInfWindows : List (ℚ × (ℚ × ℤ)) := [(crossTailRoot ^ 2, crossWindowInf)]

/-- The check that a row `(z, S)` of `strainChain` has the sum `S'` of a window `(y, S')`. -/
def strainSumCap (S : ℤ) (v : ℚ × ℤ) : Bool := S == v.2

/-- The check of a window `(y, S')` of the table of `C_y` at a row `(p, S)` of the chain of `C₂`,
with the sum `S'` of `strainChain` for `C₁`. -/
def crossCap (S : ℤ) (v : ℚ × ℤ) : Bool :=
  strainCrossBoundOk piLow τHigh (strainRowBound strainBottomValue v.2)
    (crossRowBound crossHeadRoot S) v.1

/-- The check of a bound `t` of `√2 ∫_0^∞ F` at a row `(p, S)` of the chain of `C₂` with
`(2^16)² ≤ p`. -/
def crossTopCap (S : ℤ) (t : ℚ) : Bool :=
  crossBoundOk (crossRowBound crossHeadRoot S + 2 / crossTailRoot) t

/-- The check of a bound `y` of `(τ/2) C₁(b) + C₂(a)` for every `a` and `b` at a row `(p, S)` of
the chain of `C₂` with `(2^16)² ≤ p`, with the sum `S'` of the row `2^30` of `strainChain`. -/
def crossInfCap (S : ℤ) (v : ℚ × ℤ) : Bool :=
  strainCrossBoundOk piLow τHigh (strainRowBound strainBottomValue v.2 + strainTopBound)
    (crossRowBound crossHeadRoot S + 2 / crossTailRoot) v.1

end HolderConstants
