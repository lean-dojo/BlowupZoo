/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HolderConstants.Shear.Data.Rule
public import HolderConstants.Vertical.Data.Rule
public import HolderConstants.Vertical.Data.Outer
public import HolderConstants.Vertical.Data.Rows
public import HolderConstants.Vertical.Data.RemainderA
public import HolderConstants.Vertical.Data.RemainderB
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearInnerCells
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearInnerRemainder
public import Upstream.PDEAtlas.Analysis.Integration.CellWalkChains

/-!
# The checks of the steps of the three walks of `C₃(τ)`

## Main definitions

* `verticalOuterStep`, `verticalRowStep`, `verticalRemainderStep`: the checks `walkStepOk` of the
  first step of a stored walk, for the outer walk, the walk of rows and the walk of the remainder
  of `C₃(τ)` (Part I, Lemma 3.5) with the meshes, the cells and the ends of
  `HolderConstants.Vertical.Data.Rule`.
* `verticalRemainder`: the stored nodes of the walk of the remainder of `C₃(τ)`, its pieces joined.
-/

@[expose] public section

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The stored nodes of the walk of the remainder of `C₃(τ)`. -/
def verticalRemainder : List (ℚ × ℤ) := verticalRemainderA ++ verticalRemainderB

/-- The check of the first step of a list of stored nodes of the outer walk of `C₃(τ)`, to
`R = (2^20)²`. -/
def verticalOuterStep : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearSlabRight shearCellRatio)
    (verticalHighRoot * verticalHighRoot)

/-- The check of the first step of a list of stored nodes of the walk of rows of `C₃(τ)`, to
`0.5774`. -/
def verticalRowStep : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearRowSlab verticalRowRatio)
    verticalRowEnd

/-- The check of the first step of a list of stored nodes of the walk of the remainder of `C₃(τ)`,
to `1 - δ`. -/
def verticalRemainderStep : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextRow verticalRemainderRatio) shearRemainderCell
    (1 - verticalLowRoot * verticalLowRoot)

end HolderConstants
