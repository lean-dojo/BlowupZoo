/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Rows
public meta import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Rows
public import CAS.Numerics.Tactic

/-!
# The remainder rows `5376` to `8063`, block by block

One of the three shards of the same form, one range of rows per file. The three checks
`blocks_checked_6`, `blocks_checked_7` and `blocks_checked_8` are computations that the kernel runs
(`cega`). `rowCheck_all` in `DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table`
joins the shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.RemainderBounds

/-- The rows of the blocks `42` to `48` pass their ball tests. -/
theorem blocks_checked_6 :
    natAll 7 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (42 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `49` to `55` pass their ball tests. -/
theorem blocks_checked_7 :
    natAll 7 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (49 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `56` to `62` pass their ball tests. -/
theorem blocks_checked_8 :
    natAll 7 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (56 + b) k)) = true := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.RemainderBounds
