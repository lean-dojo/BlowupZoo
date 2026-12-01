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
# The second derivative square rows `0` to `2047`, block by block

One of the four shards of the same form, one range of rows per file. The four checks
`blocks_checked_0`, `blocks_checked_1`, `blocks_checked_2` and `blocks_checked_3` are computations
that the kernel runs (`cega`). `rowCheck_all` in
`DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Table` joins the shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares

/-- The rows of the blocks `0` to `3` pass their ball tests. -/
theorem blocks_checked_0 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (0 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `4` to `7` pass their ball tests. -/
theorem blocks_checked_1 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (4 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `8` to `11` pass their ball tests. -/
theorem blocks_checked_2 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (8 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `12` to `15` pass their ball tests. -/
theorem blocks_checked_3 :
    natAll 4 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (12 + b) k)) = true := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares
