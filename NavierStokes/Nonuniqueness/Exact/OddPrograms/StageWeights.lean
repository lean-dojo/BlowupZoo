/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageChecks
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StencilPrograms

/-!
# The natural weights of the first stages of a stored odd field

## Motivation

A first stage of the row program of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5) is a sum of data rows against the numbers of a family of
modes at a node `β`. Which natural numbers, the same at every node, bound the modes of each
family, so that one check of weighted sums of the data bounds every stage at every node?

## The idea

A mode of a family is a trigonometric function of `β` with a size that depends on its index
`m` and on the transform, not on `β`: `1` for a value, `2m + 2` or `2m + 1` for a first
derivative and for a quotient by `sin β` or `cos β` written as a sum of modes, the square for
a second derivative. A word of the program is within `u` units of `2⁻⁶²` of a mode, so `u`
times the size is a natural weight of both the mode and the distance of its number. The polar
stage sums the radial data against a three-term stencil of two families, so its weight is the
stencil of the weights with all signs `+`.

This module has definitions only, so that the kernel checks of the weighted sums of the data
import no proof: a change in a proof does not make the kernel repeat a check.

## Main results

Definitions only (scope: all numbers).

* `laterWeight u t m`: the weight of the row `m` of the family of the columns `l ≥ 1`, of the
  swirl and of the pressure under the transform `t`.
* `firstWeight M u t m`: the weight of the row `m` of the family of column `0` of a field with
  `M` radial modes under the transform `t`.
* `stencilWeight w₀ wp wm W i`: the stencil of natural weights with all signs `+`.
* `polarStageWeight M WE WO`: the weights of the terms of the polar first stage.

## Relations

The weights are made of `InverseResidual.stageWOne`, `stageWDeriv`, `stageWDeriv2`,
`stageWOdd` (`Exact/InverseResidual/OperatorStageChecks.lean`) and of `mergedCoef`
(`StencilPrograms.lean`). `cast_stencilWeight` and the bound of a stencil of a family are in
`StageModes.lean`; `modesNear_polarMode`, which says that `polarStageWeight` bounds the family
of the polar stage, is in `StageNear.lean`; `RowKernel.modesNear_laterCoef`,
`modesNear_firstCoef`, `laterCoef_le`, `firstCoef_le`, which say that the two weights bound
the families and the numbers of the program at a node, are in `NodeRecords.lean`. The kernel
checks of the weighted sums of the data against these weights
(`InverseResidual.weightedBlockCheck`) are in `ExactCert/OddPrograms/EigenDataCaps.lean`,
`DataCapsCheck‹j›.lean` and `AuxiliaryDataCaps.lean`.

## What stays open

Nothing here: a definition proves nothing. The weight `2M + 4` of the quotient by `sin β` of
column `0` is not the smallest one.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The natural weight of the row `m` of the family `sin ((2m+2)β)` of the columns `l ≥ 1`, of
the swirl and of the pressure under the transform `t`, for words within `u` units of `2⁻⁶²`:
`u` times `1` for the value (`t = 0`), `(2m+2)²` for the second derivative (`t = 2`) and
`2m + 2` for the first derivative and the two quotients (every other `t`). -/
def laterWeight (u t m : ℕ) : ℕ :=
  Nat.mul u (cond (Nat.beq t 0) (stageWOne m)
    (cond (Nat.beq t 2) (stageWDeriv2 m) (stageWDeriv m)))

/-- The natural weight of the row `m` of the family `cos ((2m+1)β)` of column `0` of a field
with `M` radial modes under the transform `t`, for words within `u` units of `2⁻⁶²`: `u` times
`1` for the value (`t = 0`), `(2m+1)²` for the second derivative (`t = 2`), `2M + 4` for the
quotient by `sin β` (`t = 3`) and `2m + 1` for the first derivative and the quotient by `cos β`
(every other `t`). -/
def firstWeight (M u t m : ℕ) : ℕ :=
  Nat.mul u (cond (Nat.beq t 0) (stageWOne m)
    (cond (Nat.beq t 2) (Nat.pow (stageWOdd m) 2)
      (cond (Nat.beq t 3) (Nat.add (Nat.mul 2 M) 4) (stageWOdd m))))

/-- The stencil of natural weights `W` with all signs `+`:
`w₀ W_i + wp i W_(i+1) + wm i W_(i-1)`, where the last term is absent at `i = 0`. It bounds the
stencil of a family bounded by `W`, and its distance to the stencil of its numbers. -/
def stencilWeight (w₀ : ℕ) (wp wm W : ℕ → ℕ) (i : ℕ) : ℕ :=
  w₀ * W i + wp i * W (i + 1) + wm i * (if i = 0 then 0 else W (i - 1))

/-- The natural weights of the terms of the polar first stage from the weights `WE`, `WO` of
the two families: the stencils `6 W_i + (2i+3) W_(i+1) + (2i+1) W_(i-1)` of `WE` for the terms
`k < M` and `6 W_i + (2i+2) W_(i+1) + 2i W_(i-1)` of `WO`, at the index `k - M`, after that. -/
def polarStageWeight (M : ℕ) (WE WO : ℕ → ℕ) : ℕ → ℕ :=
  mergedCoef M (stencilWeight 6 (fun i ↦ 2 * i + 3) (fun i ↦ 2 * i + 1) WE)
    (stencilWeight 6 (fun i ↦ 2 * i + 2) (fun i ↦ 2 * i) WO)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
