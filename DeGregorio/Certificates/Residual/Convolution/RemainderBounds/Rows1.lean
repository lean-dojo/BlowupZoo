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
# The remainder rows `2688` to `5375`, block by block

One of the three shards of the same form, one range of rows per file. The three checks
`blocks_checked_3`, `blocks_checked_4` and `blocks_checked_5` are computations that the kernel runs
(`cega`). `rowCheck_all` in `DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table`
joins the shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.RemainderBounds

/-- The rows of the blocks `21` to `27` pass their ball tests. -/
theorem blocks_checked_3 :
    natAll 7 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (21 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `28` to `34` pass their ball tests. -/
theorem blocks_checked_4 :
    natAll 7 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (28 + b) k)) = true := by
  cega [fast]

/-- The rows of the blocks `35` to `41` pass their ball tests. -/
theorem blocks_checked_5 :
    natAll 7 (fun b ↦ natAll 128 (fun k ↦ fastRowCheck (35 + b) k)) = true := by
  cega [fast]

end DeGregorio.Certificates.Residual.Convolution.RemainderBounds
