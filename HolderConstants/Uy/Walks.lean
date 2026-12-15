/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HolderConstants.Shear.Data.Rule
public import HolderConstants.Vertical.Data.Rule
public import HolderConstants.Uy.Data.Rule
public import HolderConstants.Uy.Data.Outer1
public import HolderConstants.Uy.Data.Outer2
public import HolderConstants.Uy.Data.Outer3
public import HolderConstants.Uy.Data.Outer4
public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearOuterWalkFrom
public import Upstream.PDEAtlas.Analysis.Integration.CellWalkChains

/-!
# The checks of the steps of the outer walks of the windows of `C₄(τ)` near `m = 1`

## Main definitions

* `uyOuterStep1`, ..., `uyOuterStep4`: the checks `walkStepOk` of the first step of a stored outer
  walk from `m_j` of `C₄(τ)` (Part I, Lemma 3.5 for `u_y`), with the slabs `shearSlabFrom` from
  `m_j` of `HolderConstants.Uy.Data.Rule`.
-/

@[expose] public section

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The check of the first step of a list of stored nodes of the outer walk from `m1` of `C₄(τ)`, to
`R = (2^20)²`. -/
def uyOuterStep1 : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearSlabFrom shearCellRatio uyNode1)
    (verticalHighRoot * verticalHighRoot)

/-- The check of the first step of a list of stored nodes of the outer walk from `m2` of `C₄(τ)`, to
`R = (2^20)²`. -/
def uyOuterStep2 : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearSlabFrom shearCellRatio uyNode2)
    (verticalHighRoot * verticalHighRoot)

/-- The check of the first step of a list of stored nodes of the outer walk from `m3` of `C₄(τ)`, to
`R = (2^20)²`. -/
def uyOuterStep3 : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearSlabFrom shearCellRatio uyNode3)
    (verticalHighRoot * verticalHighRoot)

/-- The check of the first step of a list of stored nodes of the outer walk from `m4` of `C₄(τ)`, to
`R = (2^20)²`. -/
def uyOuterStep4 : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearSlabFrom shearCellRatio uyNode4)
    (verticalHighRoot * verticalHighRoot)

end HolderConstants
