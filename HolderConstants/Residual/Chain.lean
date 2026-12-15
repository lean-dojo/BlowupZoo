/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HolderConstants.Constants
public import HolderConstants.Residual.Data.Cases
public import HolderConstants.Residual.Data.Rows1a
public import HolderConstants.Residual.Data.Rows2a
public import HolderConstants.Residual.Data.Rows2b
public import HolderConstants.Residual.Data.Rows3a
public import HolderConstants.Residual.Data.Rows3b
public import HolderConstants.Residual.Data.Rows4a
public import HolderConstants.Residual.Data.Rows4b
public import HolderConstants.Residual.Data.Rows4c
public import HolderConstants.Residual.Table
public import HolderConstants.Shear.Data.Rule
public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualCases

/-!
# The four chains of `v_x`

## Main definitions

* `residualStep1` to `residualStep4`: PDEAtlas's walk of one slab of `v_x` with the weight
  `τHigh ≥ τ`, the bound `vxX √2 π` of the envelope and the parameters of the range of `B`.
* `residualChain1` to `residualChain4`: the chains of slabs of `C₁(τ)`, one for each range of `B`.
* `residualEnd1` to `residualEnd4`: their last rows.
-/

@[expose] public section

open IncompressibleFlow.SharpHolder

namespace HolderConstants

/-- The check of the first slab of a chain of `v_x` for `B ≤ 6`: PDEAtlas's walk of one slab of
`shearResidualNext (1/128)` with the weight `τHigh`, the bound `vxX √2 π` of the envelope, the
parameters `residualCase₁` and the lower table `residualTable`. -/
def residualStep1 : List (ℚ × ℚ × ℚ × ℤ) → Bool :=
  shearResidualStepOk shearCellRatio τHigh vxX residualCase₁.1 residualCase₁.2 residualTable

/-- The rows `(t_m, U_m, M_m, D_m)`, `m ≥ 1`, of the chain 1 of `v_x`. -/
def residualRows1 : List (ℚ × ℚ × ℚ × ℤ) := residualRows1a

/-- The chain 1 of `v_x`: the row `residualHead1`, then the rows `residualRows1`. -/
def residualChain1 : List (ℚ × ℚ × ℚ × ℤ) := residualHead1 :: residualRows1

/-- The last row of the chain 1 of `v_x`. -/
def residualEnd1 : ℚ × ℚ × ℚ × ℤ := residualChain1.getLast (List.cons_ne_nil _ _)

/-- The check of the first slab of a chain of `v_x` for `6 < B ≤ 8`: PDEAtlas's walk of one slab of
`shearResidualNext (1/128)` with the weight `τHigh`, the bound `vxX √2 π` of the envelope, the
parameters `residualCase₂` and the lower table `residualTable`. -/
def residualStep2 : List (ℚ × ℚ × ℚ × ℤ) → Bool :=
  shearResidualStepOk shearCellRatio τHigh vxX residualCase₂.1 residualCase₂.2 residualTable

/-- The rows `(t_m, U_m, M_m, D_m)`, `m ≥ 1`, of the chain 2 of `v_x`. -/
def residualRows2 : List (ℚ × ℚ × ℚ × ℤ) := residualRows2a ++ residualRows2b

/-- The chain 2 of `v_x`: the row `residualHead2`, then the rows `residualRows2`. -/
def residualChain2 : List (ℚ × ℚ × ℚ × ℤ) := residualHead2 :: residualRows2

/-- The last row of the chain 2 of `v_x`. -/
def residualEnd2 : ℚ × ℚ × ℚ × ℤ := residualChain2.getLast (List.cons_ne_nil _ _)

/-- The check of the first slab of a chain of `v_x` for `8 < B ≤ 10`: PDEAtlas's walk of one slab of
`shearResidualNext (1/128)` with the weight `τHigh`, the bound `vxX √2 π` of the envelope, the
parameters `residualCase₃` and the lower table `residualTable`. -/
def residualStep3 : List (ℚ × ℚ × ℚ × ℤ) → Bool :=
  shearResidualStepOk shearCellRatio τHigh vxX residualCase₃.1 residualCase₃.2 residualTable

/-- The rows `(t_m, U_m, M_m, D_m)`, `m ≥ 1`, of the chain 3 of `v_x`. -/
def residualRows3 : List (ℚ × ℚ × ℚ × ℤ) := residualRows3a ++ residualRows3b

/-- The chain 3 of `v_x`: the row `residualHead3`, then the rows `residualRows3`. -/
def residualChain3 : List (ℚ × ℚ × ℚ × ℤ) := residualHead3 :: residualRows3

/-- The last row of the chain 3 of `v_x`. -/
def residualEnd3 : ℚ × ℚ × ℚ × ℤ := residualChain3.getLast (List.cons_ne_nil _ _)

/-- The check of the first slab of a chain of `v_x` for `B > 10`: PDEAtlas's walk of one slab of
`shearResidualNext (1/128)` with the weight `τHigh`, the bound `vxX √2 π` of the envelope, the
parameters `residualCase₄` and the lower table `residualTable`. -/
def residualStep4 : List (ℚ × ℚ × ℚ × ℤ) → Bool :=
  shearResidualStepOk shearCellRatio τHigh vxX residualCase₄.1 residualCase₄.2 residualTable

/-- The rows `(t_m, U_m, M_m, D_m)`, `m ≥ 1`, of the chain 4 of `v_x`. -/
def residualRows4 : List (ℚ × ℚ × ℚ × ℤ) := residualRows4a ++ residualRows4b ++ residualRows4c

/-- The chain 4 of `v_x`: the row `residualHead4`, then the rows `residualRows4`. -/
def residualChain4 : List (ℚ × ℚ × ℚ × ℤ) := residualHead4 :: residualRows4

/-- The last row of the chain 4 of `v_x`. -/
def residualEnd4 : ℚ × ℚ × ℚ × ℤ := residualChain4.getLast (List.cons_ne_nil _ _)

end HolderConstants
