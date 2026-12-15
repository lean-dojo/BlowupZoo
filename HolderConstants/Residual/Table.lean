/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HolderConstants.Residual.Data.Bottom
public import HolderConstants.Residual.Data.Lower01
public import HolderConstants.Residual.Data.Lower02
public import HolderConstants.Residual.Data.Lower03
public import HolderConstants.Residual.Data.Lower04
public import HolderConstants.Residual.Data.Lower05
public import HolderConstants.Residual.Data.Lower06
public import HolderConstants.Residual.Data.Lower07
public import HolderConstants.Residual.Data.Lower08
public import HolderConstants.Residual.Data.Lower09
public import HolderConstants.Residual.Data.Lower10
public import HolderConstants.Residual.Data.Lower11
public import HolderConstants.Residual.Data.Lower12
public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains

/-!
# The lower table of `v_x`

## Main definitions

* `residualMid`: the entries `(ℓ, u, N)` of the lower table of `v_x` from about `0.0591`, where
  `residualBottom` ends (just below `1/16`), to about `64.33` (just above `64`).
* `residualTop`: the top entry `(64, 2^64, N)`, `N` the lower cost of `[64, ∞)`.
* `residualTable`: the lower table of `v_x`, `residualBottom`, then `residualMid` and `residualTop`
  with the values `N/2^64`.
-/

@[expose] public section

open IncompressibleFlow.SharpHolder

namespace HolderConstants

/-- The entries `(ℓ, u, N)` of the lower table of `v_x` from about `0.0591`, where
`residualBottom` ends, to about `64.33`, above the start `64` of `residualTop`. -/
def residualMid : List (ℚ × ℚ × ℤ) := [
  residualLower0, residualLower1, residualLower2, residualLower3, residualLower4, residualLower5,
  residualLower6, residualLower7, residualLower8, residualLower9, residualLower10, residualLower11,
  residualLower12, residualLower13, residualLower14, residualLower15, residualLower16,
  residualLower17, residualLower18, residualLower19, residualLower20, residualLower21,
  residualLower22, residualLower23, residualLower24, residualLower25, residualLower26,
  residualLower27, residualLower28, residualLower29, residualLower30, residualLower31,
  residualLower32, residualLower33, residualLower34, residualLower35, residualLower36,
  residualLower37, residualLower38, residualLower39, residualLower40, residualLower41,
  residualLower42, residualLower43, residualLower44, residualLower45, residualLower46,
  residualLower47, residualLower48, residualLower49, residualLower50, residualLower51,
  residualLower52, residualLower53, residualLower54, residualLower55, residualLower56,
  residualLower57, residualLower58, residualLower59, residualLower60, residualLower61,
  residualLower62, residualLower63, residualLower64, residualLower65, residualLower66,
  residualLower67, residualLower68, residualLower69, residualLower70, residualLower71,
  residualLower72, residualLower73, residualLower74, residualLower75, residualLower76,
  residualLower77, residualLower78, residualLower79, residualLower80, residualLower81,
  residualLower82, residualLower83, residualLower84, residualLower85]

/-- The top entry of the lower table of `v_x`. -/
def residualTop : List (ℚ × ℚ × ℤ) := [residualLower86]

/-- The lower table of `v_x`: the entries near the axis, then those of the lower costs of slabs. -/
def residualTable : List (ℚ × ℚ × ℚ) :=
  shearLowerTableOfSlabs residualBottom residualMid residualTop

end HolderConstants
