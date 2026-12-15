/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HolderConstants.Constants
public import HolderConstants.Shear.Data.Nodes1
public import HolderConstants.Shear.Data.Nodes2
public import HolderConstants.Shear.Data.Nodes3
public import HolderConstants.Shear.Data.Nodes4
public import HolderConstants.Shear.Data.Rule
public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearHolderChains

/-!
# The chain of segments of `u_y`

## Main definitions

* `shearStep`: PDEAtlas's walk of the slabs of `u_y` with the weight `τHigh ≥ τ` and the bound
  `uyX √2 π` of the envelope, one segment of the chain.
* `shearChain`: the chain of segments of `C₂(τ)`, the row `shearHead`, then the rows of
  `shearNodes`.
* `shearTop`: the last row of the chain, at the height `(2^15)²`.
-/

@[expose] public section

open IncompressibleFlow.SharpHolder

namespace HolderConstants

/-- The check of the first segment of a chain of `u_y`: PDEAtlas's walk of the slabs of the mesh
`shearHolderNext` with the weight `τHigh` and the bound `uyX √2 π` of the envelope. -/
def shearStep : List (ℚ × ℚ × ℚ) → Bool :=
  shearHolderStepOk shearCellRatio shearHolderNext shearFuel τHigh uyX

/-- The rows `(t_m, U_m, M_m)`, `m ≥ 1`, of the chain of segments of `u_y`. -/
def shearNodes : List (ℚ × ℚ × ℚ) := shearNodes₁ ++ shearNodes₂ ++ shearNodes₃ ++ shearNodes₄

/-- The chain of segments of `u_y`: the row `shearHead`, then the rows `shearNodes`. -/
def shearChain : List (ℚ × ℚ × ℚ) := shearHead :: shearNodes

/-- The last row of the chain of segments of `u_y`. -/
def shearTop : ℚ × ℚ × ℚ := shearChain.getLast (List.cons_ne_nil _ _)

end HolderConstants
