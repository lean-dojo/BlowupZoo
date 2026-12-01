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
# The second derivative square rows `2048` to `4095`, block by block

One of the four shards of the same form, one range of rows per file. The four checks
`blocks_checked_4`, `blocks_checked_5`, `blocks_checked_6` and `blocks_checked_7` are computations
that the kernel runs (`cega`). `rowCheck_all` in
`DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Table` joins the shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares

/-- The rows of the blocks `16` to `19` pass their ball tests. -/
theorem blocks_checked_4 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (16 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `20` to `23` pass their ball tests. -/
theorem blocks_checked_5 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (20 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `24` to `27` pass their ball tests. -/
theorem blocks_checked_6 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (24 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `28` to `31` pass their ball tests. -/
theorem blocks_checked_7 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (28 + b) k)) = true := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares
