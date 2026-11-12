/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Rows
public meta import DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Rows
public import CAS.Numerics.Tactic

/-! # The derivative square rows `0` to `4095`, block by block -/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.DerivativeSquares

/-- The rows of the blocks `0` to `7` pass their ball tests. -/
theorem blocks_checked_0 :
    natAll 8 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (0 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `8` to `15` pass their ball tests. -/
theorem blocks_checked_1 :
    natAll 8 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (8 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `16` to `23` pass their ball tests. -/
theorem blocks_checked_2 :
    natAll 8 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (16 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `24` to `31` pass their ball tests. -/
theorem blocks_checked_3 :
    natAll 8 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (24 + b) k)) = true := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.DerivativeSquares
