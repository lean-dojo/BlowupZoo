/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.MassRowPrograms

/-!
# The kernel programs of the mass rows of a stored odd field

## Motivation

The mass Gram matrix `H i j = ∫ ⟨Φ_i, Φ_j⟩` of the 25 odd inverse fields is behind (4.81) of
Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43). The even fields have kernel
programs for their mass rows (`Exact/Trial/MassRowPrograms.lean`). Which programs does the
kernel run for a field in the stored odd layout
`Eigenpair.CandidateCoefficients`, whose first spherical column is a cosine series in `β` and
whose polar array is not stored?

## The idea

Only the first stage of the even program reads the data, so only the first stage is new. At a
node `β_a` of the mass rule it contracts the data rows of a field with numbers that depend on
the radial index only, one row of 150 slots for each of the three components:

* radial: the columns `l ≥ 1` with the words of `sin((2m+2)β_a)` and the column `0` with the
  words of `cos((2m+1)β_a)`. The two are terms of one combination: the term `k < M` is the data
  row `m = k` with the slot `0` cleared (`laterRow`), the term `k ≥ M` is the data row
  `m = k - M` with every other slot cleared (`firstRow`);
* polar: the same radial rows with other numbers. The polar array of the layout is the
  divergence overwrite of the radial one, so its column sum at `β` is `-1/μ_l` times the sum of
  the radial coefficients against the compactified divergence of the radial modes. Four times
  the divergence of the mode `m` is a combination of three words with the integer weights `6`,
  `2m+3`, `-(2m+1)` (sines) or `6`, `2m+2`, `-2m` (cosines). No polar row is stored;
* swirl: the swirl rows with the words of `sin((2m+2)β_a)`.

At `β = π/2` the weighted tables are minus the `β`-derivatives of the tables of the
components. The program takes the derivatives, and level 8's factor `massNodeT 303 = -1` has
the sign. The radial modes have the integer derivatives `(-1)^(m+1) (2m+2)` and
`(-1)^(m+1) (2m+1)` there, and the derivative of the polar column sum is zero. The words are
scaled down by `2¹⁰` (radial, swirl) and `2¹¹` (polar), so that the derivative row and
the polar rows fit slots of the width of the data.

The second stage is the even one: the row is rounded into slots of 127 bits (`roundRow`), and
level 8's `massSpread`, `massCombined`, `massEntry` pair two rows with packed columns of an
integer matrix of the angular parts. For this layout the angular parts are the zonal harmonics
of odd degree, minus their derivatives, and the sines `sin((2l+2)θ)`. The first two families
are orthogonal for the weight `sin θ`, so their matrices are diagonal (`angularDiag`); the
third has the dense matrix of the moments `1/(1 - 4k²)` of the sine rule (`swirlEntry`). The
entries are on the grid `2⁻¹⁹³`. They are the Gram numbers divided by the squares of the scales
of the first stage: `2²⁰` times the Gram number for the radial component and the swirl,
`2¹⁸ / ((2l+1)(2l+2))²` times it for the polar component. The two diagonal matrices are rounded
up. The swirl matrix is rounded to the nearest integer, and its diagonal is raised by `75`
units for the rounding of its 150 by 150 entries.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
check.

## Main results

Definitions only (scope: all stored odd fields with `M` radial modes and 150 columns given by
radial and swirl rows of any slot width `w`, all roundings `r`, all word literals).

* `laterRow`, `firstRow`, `stageData`, `stageCount`: the data rows of the first stage.
* `nodeWord`, `modeCoef`, `lastCoef`, `divergenceCoef`, `stageOffset`, `stageCoef`: the numbers
  of the first stage with their offsets.
* `stage`, `rowStage`: the rounded first stage of a component at a node, and at the row `a` of
  the mass rule (node `2a` of the words of the rule 606; the row 303 is `β = π/2`).
* `angularDiag`, `swirlEntry`, `angularEntry`, `massCol`: the integer matrices of the angular
  parts and their packed columns.

## Relations

`roundRow`, `rowGramOf`, `rowPartialOf`, `rowPartialCheckOf`, `rowPartialArr`, `rowPartialSums`
(`Exact/Trial/MassRowPrograms.lean`) take the rows `rowStage` and the columns `massCol` as they
take the even ones. `massWidth`, `massSpread`, `massCombined`, `massEntry`, `massRowWeight` are
level 8's (`Profile/FiniteRank/MassGramRows.lean`, `MassGramCheck.lean`); the words are read
as level 8's `sinWord`, `cosWord` (`Profile/FiniteRank/InteractionCertificate.lean`). The even
first stage is `roundedStage` with level 8's `betaCoef`. The fields are
`Eigenpair.CandidateCoefficients` (`Profile/Eigenpair/Candidate.lean`), with the divergence of
the radial modes in `Profile/Eigenpair/RadialReconstruction.lean`. The meaning of the first
stage is proved in `StageSlots.lean`, `StageCoefs.lean` and `StageSound.lean` of this folder,
the meaning of the integer matrices in `AngularGram.lean` and `AngularMatrix.lean`, and the
bound of the mass form in `MassRows.lean`; the instance for the 25 odd inverse fields is in
`ExactCert/OddFields/`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-! ### The data rows of the first stage -/

/-- A data row of slots of width `w` with the slot `0` cleared: the signed slot `0` becomes
zero and the others stay. The columns `l ≥ 1` of a stored odd field. -/
def laterRow (w x : ℕ) : ℕ :=
  Nat.add (Nat.sub x (Nat.mod x (Nat.pow 2 w))) (slotBias w)

/-- A data row of `q` slots of width `w` with every slot but the slot `0` cleared. The column
`0` of a stored odd field. -/
def firstRow (w q x : ℕ) : ℕ :=
  Nat.add (Nat.mod x (Nat.pow 2 w)) (Nat.sub (biasRow w q) (slotBias w))

/-- The data row of the term `k` of the first stage of component `c` (`0` radial, `1` polar,
`2` swirl), from the radial rows `rad` and the swirl rows `sw` of a field with `M` radial
modes. The swirl has the terms `k < M`. The radial and the polar component have the terms
`k < 2M` on the radial rows: the columns `l ≥ 1` of the row `k` for `k < M`, the column `0` of
the row `k - M` after that. -/
def stageData (w M : ℕ) (rad sw : ℕ → ℕ) (c k : ℕ) : ℕ :=
  cond (Nat.beq c 2) (sw k)
    (cond (Nat.blt k M) (laterRow w (rad k)) (firstRow w 150 (rad (Nat.sub k M))))

/-- The number of terms of the first stage of component `c`. -/
def stageCount (M c : ℕ) : ℕ := cond (Nat.beq c 2) M (Nat.mul 2 M)

/-! ### The numbers of the first stage -/

/-- The word of `cos(k a π/(2N))` (`s = 0`) or `sin(k a π/(2N))` (`s = 1`) of a literal of
words of the rule `N`, offset `2^63`. Level 8's `cosWordAt N lit a k` is the case `s = 0`, and
its `betaSinCoef N lit a m` the case `s = 1`, `k = 2m + 2`. -/
def nodeWord (N lit a s k : ℕ) : ℕ := slot 64 (2 * (k * a % (4 * N)) + s) lit

/-- The number of the radial mode `m` at the node `a π/(2N)`, on the grid `2⁻⁵²` with the
offset `2^53`: the word of `cos((2m+1)β)` for the first column, of `sin((2m+2)β)` for the
later ones, divided by `2¹⁰`. -/
def modeCoef (N lit a : ℕ) (first : Bool) (m : ℕ) : ℕ :=
  Nat.div (cond first (nodeWord N lit a 0 (2 * m + 1)) (nodeWord N lit a 1 (2 * m + 2)))
    (2 ^ 10)

/-- The number of the `β`-derivative of the radial mode `m` at `β = π/2`, on the grid `2⁻⁵²`
with the offset `(2M+2) 2^52`: `(-1)^(m+1) (2m+1)` for the first column and
`(-1)^(m+1) (2m+2)` for the later ones, for `m ≤ M`. -/
def lastCoef (M : ℕ) (first : Bool) (m : ℕ) : ℕ :=
  cond (Nat.beq (m % 2) 0)
    (Nat.mul (Nat.sub (2 * M + 2) (cond first (2 * m + 1) (2 * m + 2))) (2 ^ 52))
    (Nat.mul (Nat.add (2 * M + 2) (cond first (2 * m + 1) (2 * m + 2))) (2 ^ 52))

/-- The number of four times the compactified divergence of the radial mode `m` at the node
`a π/(2N)`, on the grid `2⁻⁵¹` with the offset `(4M+10) 2^52`, for `m ≤ M`:
`6 cos((2m+1)β) + (2m+2) cos((2m+3)β) - 2m cos((2m-1)β)` for the first column and
`6 sin((2m+2)β) + (2m+3) sin((2m+4)β) - (2m+1) sin(2mβ)` for the later ones, from three words,
divided by `2¹¹`. -/
def divergenceCoef (N M lit a : ℕ) (first : Bool) (m : ℕ) : ℕ :=
  Nat.add
    (Nat.div
      (cond first
        (Nat.add
          (Nat.add (Nat.mul 6 (nodeWord N lit a 0 (2 * m + 1)))
            (Nat.mul (2 * m + 2) (nodeWord N lit a 0 (2 * m + 3))))
          (Nat.mul (2 * m) (Nat.sub (2 ^ 64) (nodeWord N lit a 0 (2 * m - 1)))))
        (Nat.add
          (Nat.add (Nat.mul 6 (nodeWord N lit a 1 (2 * m + 2)))
            (Nat.mul (2 * m + 3) (nodeWord N lit a 1 (2 * m + 4))))
          (Nat.mul (2 * m + 1) (Nat.sub (2 ^ 64) (nodeWord N lit a 1 (2 * m))))))
      (2 ^ 11))
    (Nat.mul (cond first (4 * (M - m) + 2) (4 * (M - m))) (2 ^ 52))

/-- The offset of the numbers of the first stage: `(4M+10) 2^52` for the polar component,
`(2M+2) 2^52` for the derivatives at `β = π/2`, `2^53` otherwise. -/
def stageOffset (M : ℕ) (last pol : Bool) : ℕ :=
  cond pol (Nat.mul (4 * M + 10) (2 ^ 52)) (cond last (Nat.mul (2 * M + 2) (2 ^ 52)) (2 ^ 53))

/-- The number of the term `k` of the first stage of component `c` at the node `a π/(2N)`, or
at `β = π/2` for `last`: `modeCoef` or `lastCoef` for the radial component and the swirl,
`divergenceCoef` for the polar component; at `β = π/2` the polar number is the offset, because
the `β`-derivative of the polar column sum is zero there. The terms `k ≥ M` of the radial and
the polar component belong to the first column. -/
def stageCoef (N M lit a : ℕ) (last : Bool) (c k : ℕ) : ℕ :=
  cond (Nat.beq c 2) (cond last (lastCoef M false k) (modeCoef N lit a false k))
    (cond (Nat.beq c 1)
      (cond last (stageOffset M last true)
        (cond (Nat.blt k M) (divergenceCoef N M lit a false k)
          (divergenceCoef N M lit a true (Nat.sub k M))))
      (cond last
        (cond (Nat.blt k M) (lastCoef M false k) (lastCoef M true (Nat.sub k M)))
        (cond (Nat.blt k M) (modeCoef N lit a false k) (modeCoef N lit a true (Nat.sub k M)))))

/-! ### The rounded first stage -/

/-- The first stage of component `c` (`0` radial, `1` polar, `2` swirl) of a stored odd field
with `M` radial modes at the node `a π/(2N)`, or at `β = π/2` for `last`, in slots of width
`w`, rounded by `2^r` into 127-bit slots. Twin of `roundedStage` for the stored odd layout. -/
def stage (w r N M lit a : ℕ) (last : Bool) (rad sw : ℕ → ℕ) (c : ℕ) : ℕ :=
  roundRow w r (packedRowCombination w 150 (stageCount M c) (stageOffset M last (Nat.beq c 1))
    (stageCoef N M lit a last c) (stageData w M rad sw c))

/-- The rounded first-stage row of field `j` and component `c` at the `β` row `a` of the mass
rule (index `2a` of the words of the rule 606; row `303` is `β = π/2`), for fields with 300
radial modes. Twin of `roundedRowStage`. -/
def rowStage (w r lit : ℕ) (rad sw : ℕ → ℕ → ℕ) (j c a : ℕ) : ℕ :=
  stage w r 606 300 lit (2 * a) (Nat.beq a 303) (rad j) (sw j) c

/-! ### The integer matrices of the angular parts -/

/-- The diagonal entry `l` of the matrix of the radial (`c = 0`) or polar component on the grid
`2⁻¹⁹³`, rounded up: `2^213 / (4l+3)` for `2¹⁰` times the zonal harmonic of degree `2l+1`, and
`2^211 / ((2l+1)(2l+2)(4l+3))` for its derivative divided by `(2l+1)(2l+2) / 512`. The factors
`2¹⁰` and `512 / ((2l+1)(2l+2))` undo the scaling of the first stage. -/
def angularDiag (c l : ℕ) : ℕ :=
  cond (Nat.beq c 0)
    (Nat.div (Nat.add (2 ^ 213) (4 * l + 2)) (4 * l + 3))
    (Nat.div (Nat.add (2 ^ 211) ((2 * l + 1) * (2 * l + 2) * (4 * l + 3) - 1))
      ((2 * l + 1) * (2 * l + 2) * (4 * l + 3)))

/-- The entry `(l, l')` of the matrix of the swirl on the grid `2⁻¹⁹³`: `2²⁰` times the moment
`(1/(1 - 4(l-l')²) - 1/(1 - 4(l+l'+2)²)) / 2` of `sin((2l+2)θ) sin((2l'+2)θ)` for the weight
`sin θ` on `[0, π/2]`, rounded to the nearest integer, plus `75` on the diagonal. The factor
`2²⁰` undoes the scaling of the first stage. -/
def swirlEntry (l l' : ℕ) : ℤ :=
  cond (Nat.beq l l')
    (Int.ofNat (Nat.add
      (Nat.div (Nat.add (Nat.mul (2 ^ 213) (4 * (l + l' + 2) ^ 2)) (4 * (l + l' + 2) ^ 2 - 1))
        (2 * (4 * (l + l' + 2) ^ 2 - 1))) 75))
    (Int.negOfNat (Nat.div
      (Nat.add (Nat.mul (2 ^ 213) (4 * (l + l' + 2) ^ 2 - 4 * ((l - l') + (l' - l)) ^ 2))
        ((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1)))
      (2 * ((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1)))))

/-- The entry `(l, l')` of the integer matrix of the angular parts of component `c`: diagonal
for the radial and the polar component, `swirlEntry` for the swirl. -/
def angularEntry (c l l' : ℕ) : ℤ :=
  cond (Nat.beq c 2) (swirlEntry l l')
    (cond (Nat.beq l l') (Int.ofNat (angularDiag c l)) 0)

/-- The packed column `l'` of the integer matrix of component `c`: the signed slot `149 - l`
of width `massWidth` holds `angularEntry c l l'`. -/
def massCol (c l' : ℕ) : ℕ :=
  biasedPack massWidth 150 fun k ↦ angularEntry c (Nat.sub 149 k) l'

end NavierStokes.Nonuniqueness.Exact.OddFields
