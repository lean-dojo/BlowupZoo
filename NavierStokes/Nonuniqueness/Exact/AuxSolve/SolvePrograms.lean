/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowPrograms

/-!
# The kernel program of the rows of the adjoint residual, the Stokes residual and the Laplacian

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is made
of three fields of two stored odd fields: the adjoint residual `L_Ū^* v - λ v` of the stored
eigenfunction, the Stokes residual `Δw - ∇p - η w` of the stored trial and the Laplacian `Δv`.
A rule for an integral of such a field takes, at each node `β`, the rows of coefficients in `θ`
of its three weighted components. Which program does the kernel run at a node to get these
rows as integers, without a second row program?

## The idea

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field (`RowKernel`) forms
27 leaves from 23 first stages, and three rows from the leaves. The three new fields are row
expressions over the same leaves and five more, which the stages already hold:

* the derivative in `β` of the table of each of the three sources alone: the series of the
  first stages `3, 4, 5` on the angular rows of the source, rounded (`derivLeaf`). The program
  of the residual has the tables and the weighted derivatives `cos β ∂_β U - sin β U` only;
* the eigenvalue term `22² λ sin β U / cos β` of the radial and of the polar source alone: the
  series of the vectors `12, 13`, moved up (`massLeaf`). The leaves `24, 25` of the residual add
  the pressure gradient; the leaf `26` of the swirl has none.

Four more scalars, `484 sin β cos β`, `484 sin² β`, `242 sin β cos β`, `242 sin² β`, are exact
products of the two words of the node. With `S = sin β`, `C = cos β`, the values `u i` of the
series of the leaves and the scale `22`:

* the adjoint residual is `22²` times the residual plus the pressure gradient, plus
  `484 (S C U + S² ∂_β U)`, minus twice the transport of the field by the profile, minus the
  transport of the profile by the field, plus the transposed term `(∇Ū)ᵀ v` (`adjointExpr0`,
  `adjointExpr1`, `adjointExpr2`);
* the Stokes residual is `-u_k - u_(24+k) - 242 (S C u_(3+k) + S² u_(27+k))` (`stokesExprOf`);
* the Laplacian is `-u_k - 242 (S C u_(3+k) + S² u_(27+k))` (`laplaceExprOf`).

The last two read no leaf of the profile. A product of two sine series enters with the sign
`-1`; the expressions carry this sign through the scalar `-1`.

This module has definitions only, so that a change in a proof does not make the kernel repeat
a row.

## Main results

Definitions only (scope: all program records with 150 angular columns, all nodes, all fields).

* `RowKernel.derivLeaf`, `massLeaf`, `solveLeaf`: the five new leaves and the 32 leaves.
* `RowKernel.solveScal`: the nine scalars.
* `adjointExpr0`, `adjointExpr1`, `adjointExpr2`, `adjointExprOf`, `stokesExprOf`,
  `laplaceExprOf`: the row expressions of the three fields.
* `RowKernel.adjointRow`, `stokesRow`, `laplaceRow`: the three rows of each field.
* `RowKernel.solveLeafCaps`, `solveLeafCheck`, `derivGuards`: the checks of a node.
* `solveLeafScale`, `solveScalarScale`, `solveLeafIsCos`, `solveLeafParity`: the grids of the
  32 leaves and of the nine scalars, the kinds of the series of the leaves and the parities of
  their slots.

## Relations

`RowKernel` with `stageList`, `scalars`, `leaf`, `scalarGuards` (`RowPrograms.lean`);
`velocityFamily` (`VelocityRowPrograms.lean`), the angular family of a source;
`OperatorKernel.series`, `leafU`, `leafF`, `sinB`, `cosB`, `c0`, `c1`, `c4`
(`Exact/InverseResidual/OperatorRowPrograms.lean`); `prodE`, `prodCosE`, `widenE`, `opLeafLen`
(`Exact/InverseResidual/OperatorExprs.lean`). The lengths of the 32 leaves are
`opLeafLen L K i` and their windows `leafWindow L K i` (`ExprValues.lean`), which give `4L + 1`
slots and the window `2L` from the leaf `24` on. Below the leaf `27` the tables `solveLeafScale`,
`solveLeafIsCos`, `solveLeafParity` are `opLeafScale`, `leafIsCos`, `residualLeafParity`, and
below the scalar `5` `solveScalarScale` is `opScalarScale`. The real rows that the leaves stand
for and the tables that the rows stand for are in `SolveExactRows.lean`; the soundness of the
rows is in `SolveRowsSound.lean`.

## What stays open

Nothing here: a definition proves nothing. No theorem about these programs is in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual (prodE prodCosE widenE)

/-! ### The leaves and the scalars -/

namespace RowKernel

variable (K : RowKernel)

/-- The leaf of the derivative in `β` of the table of the source `c` of the field `j` at the
node `a`: the series of the first stage `3 + c` on the angular rows of the source, rounded, as
the leaves `3, 4, 5` with the derivative stages in the place of the value stages. -/
def derivLeaf (a j c : ℕ) : ℤ :=
  K.base.leafU K.base.nA
    (K.base.series (velocityFamily c) (List.getD (K.stageList a) (Nat.add 3 c) 0) j)

/-- The leaf of `22² λ sin β U_c / cos β`, the eigenvalue term of the source `c` of the field
`j` alone, at the node `a`: the series of the vector `12 + c` on the angular rows of the
source, moved up. The leaves `24, 25` add the pressure gradient; for `c = 2` this is the leaf
`26`. -/
def massLeaf (a j c : ℕ) : ℤ :=
  K.base.leafF K.base.nA
    (K.base.series (velocityFamily c) (List.getD (K.scalars a) (Nat.add 12 c) 0) j)

/-- The 32 leaves of the field `j` at the node `a`: `0` to `26` those of the residual,
`27, 28, 29` the derivative leaves of the three sources, `30, 31` the mass leaves of the radial
and of the polar source. Zero past the 32nd. -/
def solveLeaf (a j i : ℕ) : ℤ :=
  cond (Nat.ble i 26) (K.leaf a j i)
    (cond (Nat.ble i 29) (K.derivLeaf a j (Nat.sub i 27))
      (cond (Nat.ble i 31) (K.massLeaf a j (Nat.sub i 30)) 0))

/-- The nine scalars at the node `a`: `0` to `4` those of the residual (`22 sin β cos β` and
`22 cos β` on the grid `2^-62`, `-1`, `2`, `11 cos β` on the grid `2^-62`), then
`484 sin β cos β`, `484 sin² β`, `242 sin β cos β`, `242 sin² β` on the grid `2^-142`: exact
products of the two words of the node, times `2^18`. Zero past the ninth. -/
def solveScal (a k : ℕ) : ℤ :=
  List.getD [K.base.c0 a, K.base.c1 a, -1, 2, K.base.c4 a,
    Int.mul (Int.mul 484 (Int.mul (K.base.sinB a) (K.base.cosB a))) (Int.ofNat (Nat.pow 2 18)),
    Int.mul (Int.mul 484 (Int.mul (K.base.sinB a) (K.base.sinB a))) (Int.ofNat (Nat.pow 2 18)),
    Int.mul (Int.mul 242 (Int.mul (K.base.sinB a) (K.base.cosB a))) (Int.ofNat (Nat.pow 2 18)),
    Int.mul (Int.mul 242 (Int.mul (K.base.sinB a) (K.base.sinB a))) (Int.ofNat (Nat.pow 2 18))]
    k 0

end RowKernel

/-! ### The row expressions -/

/-- `22²` times the radial row of the adjoint residual `L_Ū^* v - λ v`. With the scalars `0`
(`22 S C`), `1` (`22 C`), `2` (`-1`), `5` (`484 S C`), `6` (`484 S²`), in values:
`u₀ + 484 (S C u₃ + S² u₂₇) - 22 S C u₆ u₁₃ - 22 C (u₉ u₁₄ - u₄ u₁₄ - u₅ u₁₅)
+ 22 S C (u₃ u₁₆ + u₄ u₁₇ + u₅ u₁₈) - u₃₀`. The five products of two sine series
(`9·14`, `4·14`, `5·15`, `4·17`, `5·18`) enter with the sign `-1`. -/
def adjointExpr0 (K : ℕ) : RowExpr ℕ ℕ :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (.add (widenE K 0)
    (.smul 5 (widenE K 3)))
    (.smul 6 (widenE K 27)))
    (.smul 2 (.smul 0 (prodE 6 13))))
    (.smul 1 (prodE 9 14)))
    (.smul 2 (.smul 1 (prodE 4 14))))
    (.smul 2 (.smul 1 (prodE 5 15))))
    (.smul 0 (prodE 3 16)))
    (.smul 2 (.smul 0 (prodE 4 17))))
    (.smul 2 (.smul 0 (prodE 5 18))))
    (.smul 2 (widenE K 30))

/-- `22²` times the polar row of the adjoint residual. With the scalars `3` (`2`) and `4`
(`11 C`) in addition, in values:
`u₁ + 484 (S C u₄ + S² u₂₈) - 22 S C u₇ u₁₃ - 22 C u₁₀ u₁₄ - 44 C u₃ u₁₄ + 11 C u₁₂ (u₁₅ u₂₃)
+ 22 C (u₃ u₁₉ + u₄ u₂₀ + u₄ u₁₃ + u₅ u₂₁) - u₃₁`. No product has two sine factors. -/
def adjointExpr1 (K : ℕ) : RowExpr ℕ ℕ :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (widenE K 1)
    (.smul 5 (widenE K 4)))
    (.smul 6 (widenE K 28)))
    (.smul 2 (.smul 0 (prodE 7 13))))
    (.smul 2 (.smul 1 (prodE 10 14))))
    (.smul 2 (.smul 3 (.smul 1 (prodE 3 14)))))
    (.smul 4 (prodCosE 12 15)))
    (.smul 1 (prodE 3 19)))
    (.smul 1 (prodE 4 20)))
    (.smul 1 (prodE 4 13)))
    (.smul 1 (prodE 5 21)))
    (.smul 2 (widenE K 31))

/-- `22²` times the azimuthal row of the adjoint residual, in values:
`u₂ + 484 (S C u₅ + S² u₂₉) - 22 S C u₈ u₁₃ - 22 C u₁₁ u₁₄ - 44 C u₃ u₁₅ - 22 C u₄ (u₂₂ u₂₃)
+ 22 C u₅ u₁₃ + 11 C u₁₂ (u₁₄ u₂₃) - u₂₆`. No product has two sine factors. The eigenvalue
term of the swirl is the leaf `26`, which has no pressure gradient. -/
def adjointExpr2 (K : ℕ) : RowExpr ℕ ℕ :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (widenE K 2)
    (.smul 5 (widenE K 5)))
    (.smul 6 (widenE K 29)))
    (.smul 2 (.smul 0 (prodE 8 13))))
    (.smul 2 (.smul 1 (prodE 11 14))))
    (.smul 2 (.smul 3 (.smul 1 (prodE 3 15)))))
    (.smul 2 (.smul 3 (.smul 4 (prodCosE 4 22)))))
    (.smul 1 (prodE 5 13)))
    (.smul 4 (prodCosE 12 14)))
    (.smul 2 (widenE K 26))

/-- The expression of the row `k` of the adjoint residual: `adjointExpr0` for `k = 0`,
`adjointExpr1` for `k = 1`, `adjointExpr2` for the other `k`. -/
def adjointExprOf (K k : ℕ) : RowExpr ℕ ℕ :=
  cond (Nat.beq k 0) (adjointExpr0 K) (cond (Nat.beq k 1) (adjointExpr1 K) (adjointExpr2 K))

/-- `22²` times the row `k = 0, 1, 2` of the Stokes residual `Δv - ∇q - λ v` of a stored odd
field with its stored pressure. With the scalars `2` (`-1`), `7` (`242 S C`), `8` (`242 S²`),
in values: `-u_k - u_(24+k) - 242 (S C u_(3+k) + S² u_(27+k))`. It reads no leaf of the
profile. -/
def stokesExprOf (K k : ℕ) : RowExpr ℕ ℕ :=
  .add (.add (.add (.smul 2 (widenE K k))
    (.smul 2 (widenE K (Nat.add 24 k))))
    (.smul 2 (.smul 7 (widenE K (Nat.add 3 k)))))
    (.smul 2 (.smul 8 (widenE K (Nat.add 27 k))))

/-- `22²` times the row `k = 0, 1, 2` of the Laplacian `Δv` of a stored odd field, in values:
`-u_k - 242 (S C u_(3+k) + S² u_(27+k))`. It reads no leaf of the profile. -/
def laplaceExprOf (K k : ℕ) : RowExpr ℕ ℕ :=
  .add (.add (.smul 2 (widenE K k))
    (.smul 2 (.smul 7 (widenE K (Nat.add 3 k)))))
    (.smul 2 (.smul 8 (widenE K (Nat.add 27 k))))

/-! ### The rows and the checks of a node -/

namespace RowKernel

variable (K : RowKernel)

/-- `22²` times the row of the component `k` of the weighted adjoint residual of the field `j`
at the node `a`, on the grid of the rows of the residual program. -/
def adjointRow (a j k : ℕ) : ℤ :=
  RowExpr.pack K.base.W (K.solveLeaf a j) (K.solveScal a) (adjointExprOf K.base.K k)

/-- `22²` times the row of the component `k` of the weighted Stokes residual of the field `j`
at the node `a`, on the grid of the rows of the residual program. -/
def stokesRow (a j k : ℕ) : ℤ :=
  RowExpr.pack K.base.W (K.solveLeaf a j) (K.solveScal a) (stokesExprOf K.base.K k)

/-- `22²` times the row of the component `k` of the weighted Laplacian of the field `j` at the
node `a`, on the grid of the rows of the residual program. -/
def laplaceRow (a j k : ℕ) : ℤ :=
  RowExpr.pack K.base.W (K.solveLeaf a j) (K.solveScal a) (laplaceExprOf K.base.K k)

/-- The sums of absolute values of the 32 leaves of the field `j` at the node `a` are at most
their caps: the 27 caps of the record, `capD` for the three derivative leaves, `capM` for the
two mass leaves. -/
def solveLeafCaps (capD capM a j : ℕ) : Bool :=
  natAll 27 (fun i ↦ Nat.ble (zAbsSum K.base.W K.base.nX (K.leaf a j i)) (K.base.cap i)) &&
    natAll 3 (fun c ↦ Nat.ble (zAbsSum K.base.W K.base.nX (K.derivLeaf a j c)) capD) &&
    natAll 2 (fun c ↦ Nat.ble (zAbsSum K.base.W K.base.nX (K.massLeaf a j c)) capM)

/-- **The check of the leaves of the node `a`**: the guards of the scalars, those of the
residual program, and the caps of the 32 leaves of every field. The caps of the rows are
tested with the rows. -/
def solveLeafCheck (capD capM a : ℕ) : Bool :=
  K.scalarGuards a && natAll K.base.F (K.solveLeafCaps capD capM a)

/-- The guards of the three derivative stages at the node `a`: every slot of the first stages
`3, 4, 5`, which the derivative leaves read, fits the guard width `gD`. The residual program
guards its 23 vectors of scalars, and no vector is a derivative stage alone. -/
def derivGuards (gD a : ℕ) : Bool :=
  natAll 3 (fun c ↦ zGuard K.base.w K.base.nF gD ((K.stageList a).getD (Nat.add 3 c) 0))

end RowKernel

/-! ### The grids, the kinds and the parities of the 32 leaves and of the nine scalars -/

/-- The exponent of the grid of the leaf `i` of the 32 leaves: `222` for the leaves moved up
(`0, 1, 2`, `24, 25, 26`, `30, 31`), `80` for the rounded series (`3` to `22`, `27, 28, 29`),
`0` for the row of `2 cos θ`. Below the leaf `27` it is `InverseResidual.opLeafScale`. -/
def solveLeafScale (i : ℕ) : ℕ :=
  cond (Nat.ble i 2) 222 (cond (Nat.ble i 22) 80 (cond (Nat.beq i 23) 0
    (cond (Nat.ble i 26) 222 (cond (Nat.ble i 29) 80 222))))

/-- The exponent of the grid of the scalar `k` of the nine scalars: `62` for the scalars `0`,
`1` and `4`, `0` for the integers `-1` and `2`, `142` for the four products of two words of
the node. Below the scalar `5` it is `InverseResidual.opScalarScale`. -/
def solveScalarScale (k : ℕ) : ℕ :=
  cond (Nat.ble k 1) 62 (cond (Nat.beq k 4) 62 (cond (Nat.ble 5 k && Nat.ble k 8) 142 0))

/-- Whether the leaf `i` of the 32 leaves is the row of a cosine series (`true`) or of a sine
series (`false`). Sine rows: the 14 sine rows of the residual program (`leafIsCos`), the
derivative leaves `28, 29` of the polar and of the azimuthal source and the polar mass leaf
`31`. Cosine rows: the others, with the radial derivative leaf `27` and the radial mass leaf
`30`. Past the leaf `31` the value is not used. -/
def solveLeafIsCos : ℕ → Bool
  | 1 | 2 | 4 | 5 | 7 | 8 | 9 | 14 | 15 | 17 | 18 | 19 | 25 | 26 | 28 | 29 | 31 => false
  | _ => true

/-- The parity of the slots of the leaf `i` of the 32 leaves: the 27 parities of the residual
program (`residualLeafParity`), then `1, 1, 0` for the derivative leaves, which sit on the
angular rows of their sources as the leaves `3, 4, 5`, and `1, 1` for the mass leaves, as the
leaves `24, 25`. -/
def solveLeafParity (i : ℕ) : ℕ :=
  List.getD [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0,
    1, 1, 0, 1, 1] i 0

end NavierStokes.Nonuniqueness.Exact.OddPrograms
