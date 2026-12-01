/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Rows
public meta import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Rows
public import CAS.Numerics.Tactic

/-!
# The second derivative square rows `6144` to `8191`, block by block

One of the four shards of the same form, one range of rows per file. The four checks
`blocks_checked_12`, `blocks_checked_13`, `blocks_checked_14` and `blocks_checked_15` are
computations that the kernel runs (`cega`). `rowCheck_all` in
`DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Table` joins the shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares

/-- The rows of the blocks `48` to `51` pass their ball tests. -/
theorem blocks_checked_12 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (48 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `52` to `55` pass their ball tests. -/
theorem blocks_checked_13 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (52 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `56` to `59` pass their ball tests. -/
theorem blocks_checked_14 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (56 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `60` to `63` pass their ball tests. -/
theorem blocks_checked_15 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (60 + b) k)) = true := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares
