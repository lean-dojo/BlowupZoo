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
# The second derivative square rows `4096` to `6143`, block by block

One of the four shards of the same form, one range of rows per file. The four checks
`blocks_checked_8`, `blocks_checked_9`, `blocks_checked_10` and `blocks_checked_11` are computations
that the kernel runs (`cega`). `rowCheck_all` in
`DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Table` joins the shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares

/-- The rows of the blocks `32` to `35` pass their ball tests. -/
theorem blocks_checked_8 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (32 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `36` to `39` pass their ball tests. -/
theorem blocks_checked_9 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (36 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `40` to `43` pass their ball tests. -/
theorem blocks_checked_10 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (40 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `44` to `47` pass their ball tests. -/
theorem blocks_checked_11 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (44 + b) k)) = true := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares
