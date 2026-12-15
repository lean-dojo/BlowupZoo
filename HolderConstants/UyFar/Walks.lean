/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HolderConstants.Shear.Data.Rule
public import HolderConstants.Vertical.Data.Rule
public import HolderConstants.Uy.Data.Rule
public import HolderConstants.UyFar.Data.Rule
public import HolderConstants.UyFar.Data.Outer1
public import HolderConstants.UyFar.Data.Outer2
public import HolderConstants.UyFar.Data.Outer3
public import HolderConstants.UyFar.Data.Outer4
public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearOuterWalkFrom
public import Upstream.PDEAtlas.Analysis.Integration.CellWalkChains

/-!
# The checks of the steps of the outer walks of the windows of `C₄(τ)` for `m ≥ 1.338749`

## Main definitions

* `uyFarOuterStep1`, ..., `uyFarOuterStep4`: the checks `walkStepOk` of the first step of a stored
  outer walk from `m_j` of `C₄(τ)` (Part I, Lemma 3.5 for `u_y`), with the slabs `shearSlabFrom`
  from `m_j` (`HolderConstants.UyFar.Data.Rule`; `m1` is `uyNode5`).
-/

@[expose] public section

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

/-- The check of the first step of a list of stored nodes of the outer walk from `m1` of `C₄(τ)`, to
`R = (2^20)²`. -/
def uyFarOuterStep1 : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearSlabFrom shearCellRatio uyNode5)
    (verticalHighRoot * verticalHighRoot)

/-- The check of the first step of a list of stored nodes of the outer walk from `m2` of `C₄(τ)`, to
`R = (2^20)²`. -/
def uyFarOuterStep2 : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearSlabFrom shearCellRatio uyFarNode2)
    (verticalHighRoot * verticalHighRoot)

/-- The check of the first step of a list of stored nodes of the outer walk from `m3` of `C₄(τ)`, to
`R = (2^20)²`. -/
def uyFarOuterStep3 : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearSlabFrom shearCellRatio uyFarNode3)
    (verticalHighRoot * verticalHighRoot)

/-- The check of the first step of a list of stored nodes of the outer walk from `m4` of `C₄(τ)`, to
`R = (2^20)²`. -/
def uyFarOuterStep4 : List (ℚ × ℤ) → Bool :=
  walkStepOk (shearNextHeight shearCellRatio) (shearSlabFrom shearCellRatio uyFarNode4)
    (verticalHighRoot * verticalHighRoot)

end HolderConstants
