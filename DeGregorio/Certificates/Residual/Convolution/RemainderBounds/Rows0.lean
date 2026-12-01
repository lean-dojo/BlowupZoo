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
# The remainder rows `0` to `2687`, block by block

One of the three shards of the same form, one range of rows per file. The three checks
`blocks_checked_0`, `blocks_checked_1` and `blocks_checked_2` are computations that the kernel runs
(`cega`). `rowCheck_all` in `DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table`
joins the shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.RemainderBounds

/-- The rows of the blocks `0` to `6` pass their ball tests. -/
theorem blocks_checked_0 :
    natAll 7 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (0 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `7` to `13` pass their ball tests. -/
theorem blocks_checked_1 :
    natAll 7 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (7 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `14` to `20` pass their ball tests. -/
theorem blocks_checked_2 :
    natAll 7 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (14 + b) k)) = true := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.RemainderBounds
