/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Rows
public meta import DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Rows
public import CAS.Numerics.Tactic

/-!
# The derivative square rows `4096` to `8191`, block by block

One of the two shards of the same form, one range of rows per file. The four checks
`blocks_checked_4`, `blocks_checked_5`, `blocks_checked_6` and `blocks_checked_7` are computations
that the kernel runs (`cega`). `rowCheck_all` in
`DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Table` joins the shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.DerivativeSquares

/-- The rows of the blocks `32` to `39` pass their ball tests. -/
theorem blocks_checked_4 :
    natAll 8 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (32 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `40` to `47` pass their ball tests. -/
theorem blocks_checked_5 :
    natAll 8 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (40 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `48` to `55` pass their ball tests. -/
theorem blocks_checked_6 :
    natAll 8 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (48 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `56` to `63` pass their ball tests. -/
theorem blocks_checked_7 :
    natAll 8 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (56 + b) k)) = true := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.DerivativeSquares
