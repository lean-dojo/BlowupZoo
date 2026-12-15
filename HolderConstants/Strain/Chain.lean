/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HolderConstants.Constants
public import HolderConstants.Strain.Data.Nodes
public import HolderConstants.Strain.Data.Windows1
public import HolderConstants.Strain.Data.Windows2
public import HolderConstants.Strain.Data.Windows3
public import HolderConstants.Strain.Data.Windows4
public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.StrainChains

/-!
# The chain of slabs and the table of `C₁`

## Main definitions

* `strainChain`: the chain of slabs of `C₁`, the bottom height `2^-17` with the partial sum `0`,
  then the rows of `strainNodes`.
* `strainWindows`: the windows `(a_(j+1), t_j)` of the authors' table of `C₁(b)`.
* `strainTopWindows`: the bounds of `C₁(b)` for every `b`, the printed `2.55` of Lemma 3.1 and the
  entry of the table for `b = ∞`, both at the end `2^30` of the chain.
* `strainCap`, `strainTopCap`: the checks of a bound `t` of `C₁` at a row `(z, S)` of the chain,
  from the cost below `z` and from the cost of all heights.
-/

@[expose] public section

open IncompressibleFlow.SharpHolder

namespace HolderConstants

/-- The chain of slabs of `C₁`: the bottom height `2^-17` with the partial sum `0`, then the rows
`strainNodes`. -/
def strainChain : List (ℚ × ℤ) := (strainBottomHeight, 0) :: strainNodes

/-- The windows `(a_(j+1), t_j)` of the authors' table of `C₁(b)`. -/
def strainWindows : List (ℚ × ℚ) :=
  strainWindows₁ ++ strainWindows₂ ++ strainWindows₃ ++ strainWindows₄

/-- The bounds of `C₁(b)` for every `b`: the bound `2.55` of Part I, Lemma 3.1, and the entry of
the authors' table for `b = ∞`, as windows at the end `2^30` of the chain. -/
def strainTopWindows : List (ℚ × ℚ) := [(strainWalkEnd, uxX), (strainWalkEnd, strainWindowInf)]

/-- The check of a bound `t` of `C₁(b)` for `b ≤ z` at a row `(z, S)` of the chain. -/
def strainCap (S : ℤ) (t : ℚ) : Bool :=
  strainBoundOk piLow (strainRowBound strainBottomValue S) t

/-- The check of a bound `t` of `C₁(b)` for every `b` at a row `(z, S)` of the chain with
`2^30 ≤ z`. -/
def strainTopCap (S : ℤ) (t : ℚ) : Bool :=
  strainBoundOk piLow (strainRowBound strainBottomValue S + strainTopBound) t

end HolderConstants
