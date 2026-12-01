/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms

/-!
# The kernel programs of the gradient rows of a stored odd field

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs, with other
numbers, a matrix above the gradient Gram matrix `D i j = ∫ ∑ₖ ⟨∂ₖΦ_i, ∂ₖΦ_j⟩` of the 25 odd
inverse fields. The mass rows of a field in the stored odd layout
`Eigenpair.CandidateCoefficients` have kernel programs (`StagePrograms.lean`). Which programs
would the kernel run for the gradient rows of such a field?

## The idea

For a function `ρ` of `β` write `Div ρ = sin β cos β ρ' + (1 + cos² β) ρ` for the compactified
divergence (on a radial mode, four times it is `Eigenpair.fourDivergence`) and
`d ρ = sin β (cos β ρ' - sin β ρ)` for the factor of the gradient entries with a radial
derivative. Then `2ρ - Div ρ = -d ρ`. Let `A_l` and `C_l` be the radial and the swirl column sum
of a field in the spherical column `l`, and

* `X_l = 2 A_l - Div A_l` (the flow of the radial column sum, which is `-d A_l`),
* `dDiv_l = d (Div A_l)` (the slope of its divergence),
* `dC_l = d C_l` (the program uses `2 C_l - Div C_l = -dC_l`).

For fields with `M` radial modes and every rule with `2M + 6 < 2N`, the gradient Gram matrix of
fields of one scale `s` is `4π s` times the sum over the nodes, with the weights of the rule
(`CandidateCoefficients.integral_sum_inner_fderiv_eq_rowForm`, `gradientRowForm_eq`,
`GradientRowForm.lean`, in the rows `gradRadialRow`, `gradQuotientRow` of the field), of the
sum over the columns `l` of

`N_l (2 X_i X_j + dDiv_i dDiv_j / μ_l + (μ_l - 2) A_i A_j)`

plus the sum over the pairs of columns `l`, `l'` of

`dC_i G5 dC_j + C_i G7 C_j`

with `N_l = 1/(4l+3)`, `μ_l = (2l+1)(2l+2)`, the swirl mass moments `G5` of `swirlEntry`, and
`G7(l,l') = 2(l+1)(l'+1) (m_|l-l'| + m_(l+l'+2)) + ∑ 1/(2j+1)` over `|l-l'| ≤ j < l+l'+2`,
`m_k = 1/(1-4k²)`. The angular parts are summed in closed form, so no table is evaluated at a
node in `θ`.

The rule is a parameter of the programs: the rows are those of the trapezoid rule with `N`
intervals, read at the even indices of the words of the rule `2N`. The formula is a theorem for
`2M + 6 < 2N`, so for 300 radial modes from 304 intervals on.

So a field has five packed rows at a node `β_a`, and the second stage of the mass program
(`rowGramOf`: three rows of each field against three integer matrices) runs twice:

* triple `0` is `(X, not used, -dC)` with the matrices `(2N, 0, G5)`;
* triple `1` is `(A, dDiv, C)` with the matrices `((μ-2)N, N/μ, G7)`.

Only the numbers of the first stage are new. For `X` and `-dC` the number of a mode is
`4 modeCoef + (8M+12) 2^52 - divergenceCoef` (`flowCoef`), on the radial rows and on the swirl
rows. For `dDiv` it comes from five words (`slopeCoef`): for a mode `t(f)` of frequency `f`,
sixteen times `d (Div t(f))` is

`(f+1)(f+3) t(f+4) + 4(f+1) t(f+2) - (2f²+14) t(f) - 4(f-1) t(f-2) + (f-1)(f-3) t(f-4)`.

The rows `A` and `C` are the mass stages `stage` at `last = false` for every row: the five
numbers are trigonometric polynomials in `β`, so no row has a special last node. The row
weights are those of the trapezoid rule, `1, 2, …, 2, 1` (`trapezoidRowWeight N`).

With data numerators on the grid `2^-D`, a slot of the first stage is `2^(D+53) X`,
`-2^(D+53) dC`, `2^(D+52) A`, `2^(D+44) dDiv`, `2^(D+52) C`. After the rounding by `2^r` and
level 8's rounding by `2⁶²`, the sums of triple `0` are on the grid `2^-(2(D-r)+195)` and those
of triple `1` on the grid `2^-(2(D-r)+175)`. So the partial sum of a batch of rows is the sum
of triple `0` plus `2²⁰` times the sum of triple `1` (`gradientPartialOf`).

The two diagonal matrices of triple `1` are above their numbers. The matrix of `C` is rounded
entry by entry: the quotient towards zero and each reciprocal down, so an entry is off by less
than `301` units and a row of 150 entries by less than `2¹⁶`. Its diagonal is raised by `2¹⁶`,
as the diagonal of `swirlEntry` is raised by `75`. The sums of reciprocals are read from a
packed table `T`, an argument of the definitions, and `oddReciprocalCheck` is the kernel test
that the slots of `T` are these sums.

This module has definitions only, and one link that holds by definition, so that a change in a
proof does not make the kernel repeat a check.

## Main results

Definitions only (scope: all stored odd fields with `M` radial modes and 150 columns given by
radial and swirl rows of any slot width `w`, all roundings `r`, all word literals, all tables
`T`).

* `FiniteRank.weightedRowPartialOf`, `weightedRowPartialArr` (all row weights, all rows, all
  numbers `n` of fields): the partial sums of `rowPartialOf` with a weight function.
* `flowCoef`, `slopeWeightMax`, `slopeCoefOf`, `slopeCoef`, `gradientCoef`, `gradientOffset`:
  the numbers of the first stages with their offsets.
* `gradientStage`, `gradientRowStage`: the rounded first stage of the row `c` of the triple `t`
  at a node, and at the row `a` of the trapezoid rule with `N` intervals (node `2a` of the words
  of the rule `2N`).
* `tangentialDiag`, `swirlTangentialEntry`, `gradientEntry`, `gradientCol`: the integer
  matrices of the two triples and their packed columns.
* `oddReciprocalPrefix`, `oddReciprocalPack`, `oddReciprocalCheck`: the table of the sums of
  odd reciprocals and its check.
* `trapezoidRowWeight`, `gradientPartialOf`: the row weights and the partial sum of a batch.
* `gradientColArr`, `gradientPartialArrOf`, `gradientPartialArr`: the same partial sums as one
  array, for compiled code.

## Relations

`stage`, `stageData`, `stageCount`, `stageOffset`, `stageCoef`, `nodeWord`, `modeCoef`,
`divergenceCoef`, `angularDiag`, `swirlEntry` are those of `StagePrograms.lean`; `roundRow`,
`rowGramOf`, `rowPartialOf`, `rowPartialCheckOf`, `rowMatrix`, `rowPartialStep`,
`rowPartialSums` those of `Exact/Trial/MassRowPrograms.lean`; `massWidth`, `massRowWeight` are
level 8's (`Profile/FiniteRank/MassGramRows.lean`, `MassGramCheck.lean`). `rowPartialOf` and
`rowPartialArr` are the cases of `weightedRowPartialOf` and `weightedRowPartialArr` with the
weights `massRowWeight lit`. They are not rewritten through the new definitions here, because a
change of `MassRowPrograms.lean` would make the kernel repeat the batches of the mass rows.
Level 8's `FiniteRank.gradientOffset` is another number, the offset of its gradient factors,
and `OddFields.gradientOffset` hides it inside this namespace. The even
twin is `Exact/Trial/GradRowPrograms.lean` (`gradStage`, `gradRowGramOf`, `gradPartialOf`),
which pairs six first stages through eleven stored angular Gram matrices. The exact rule
behind the row form is `CandidateCoefficients.integral_sum_inner_fderiv_eq_nodeGramOf`
(`Exact/Candidates/OddGradientSplit.lean`): the Gram matrix of the gradients of a family is a
node Gram matrix of eighteen weighted derivative tables. The instance for the 25 odd inverse
fields is `ExactCert/OddFields/GradientPrograms.lean`.

## What stays open

Nothing for the soundness of these programs: for every rule with `2M + 6 < 2N`, fields with
`FieldRows` and stored values that pass the checks of the batches, the quadratic form of the
gradient Gram matrix is below the form of the stored matrix plus an explicit multiple of the
identity (`sum_sum_mul_mul_integral_sum_inner_fderiv_le_stored`, `GradientFinal.lean`). The
bound is from above only: the programs do not enclose the entries of the Gram matrix.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-! ### The partial sums with a weight function -/

/-- The weighted partial sum of the row Gram matrices over the `β` rows `a₀ ≤ a < a₀ + cnt`, for
rows `X j k a` and the row weights `wt a`. `rowPartialOf lit` is the case of the weights
`massRowWeight lit`. -/
def weightedRowPartialOf (wt : ℕ → ℕ) (X : ℕ → ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ)
    (a₀ cnt i j : ℕ) : ℤ :=
  Nat.rec (motive := fun _ ↦ ℤ) 0 (fun m acc ↦ acc + (wt (a₀ + m) : ℤ) *
    rowGramOf (fun j k ↦ X j k (a₀ + m)) Mcol i j) cnt

/-- **The partial sums of the mass rows are a case**: `rowPartialOf lit` is
`weightedRowPartialOf` with the weights `massRowWeight lit`, by definition. -/
example (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (a₀ cnt i j : ℕ) :
    rowPartialOf lit X Mcol a₀ cnt i j =
      weightedRowPartialOf (massRowWeight lit) X Mcol a₀ cnt i j := rfl

/-- The weighted partial sums of the row Gram matrices of the `β` rows `a₀ ≤ a < a₀ + m` with
the row weights `wt a` as one array, entry `n i + j`, for compiled code. Its entries are meant
to be those of `weightedRowPartialOf`; nothing is proved about it. `rowPartialArr n lit` is
written in the same way with the weights `massRowWeight lit`. -/
def weightedRowPartialArr (n : ℕ) (wt : ℕ → ℕ) (X : ℕ → ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ)
    (a₀ : ℕ) : ℕ → Array ℤ
  | 0 => Array.ofFn (n := n * n) fun _ ↦ 0
  | m + 1 => rowPartialStep n (weightedRowPartialArr n wt X Mcol a₀ m)
      (rowMatrix n (fun j k ↦ X j k (a₀ + m)) Mcol) (wt (a₀ + m))

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-! ### The numbers of the flow rows -/

/-- The number of the flow of the radial mode `m` at the node `a π/(2N)`, on the grid `2⁻⁵¹`
with the offset `(4M+10) 2^52`, which is `stageOffset M false true`, for `m ≤ M`:
`4 modeCoef + (8M+12) 2^52 - divergenceCoef`. It stands for
`2^51 (8t - fourDivergence) + (4M+10) 2^52`, where the mode `t` is `cos((2m+1)β)` for the first
column and `sin((2m+2)β)` for the later ones, and `8t - fourDivergence` is four times
`2t - Div t`. -/
def flowCoef (N M lit a : ℕ) (first : Bool) (m : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul 4 (modeCoef N lit a first m)) (Nat.mul (8 * M + 12) (2 ^ 52)))
    (divergenceCoef N M lit a first m)

/-! ### The numbers of the slope row -/

/-- The largest sum of the five weights of the slope row of a field with `M` radial modes:
`4f² + 8f + 20` at the frequency `f = 2M + 2`. The offset of the numbers of the slope row is
`slopeWeightMax M * 2^41`. -/
def slopeWeightMax (M : ℕ) : ℕ := 4 * (2 * M + 2) ^ 2 + 8 * (2 * M + 2) + 20

/-- The number of the slope of the divergence of a mode at the node `a π/(2N)`, from the five
words `t(f+4)`, `t(f+2)`, `t(f)`, `t(f-2)`, `t(f-4)` of the cosines (`s = 0`) or the sines
(`s = 1`) with the weights `(f+1)(f+3)`, `4(f+1)`, `-mid`, `-4(f-1)`, `(f-1)(f-3)`. A negative
weight multiplies `2^64` minus the word. The word sum is divided by `2²²` and padded to the
offset `slopeWeightMax M * 2^41` with `2^41` times the missing weight. The differences `f-1`,
`f-2`, `f-3`, `f-4` are natural. For a frequency `f ≥ 1` other than `2`, at most `2M + 2`, and
`mid = 2f² + 14`, the five weights add up to `4f² + 8f + 20` and the number stands for
`2^40 (16 d (Div t(f))) + slopeWeightMax M * 2^41`. -/
def slopeCoefOf (N M lit a s f mid : ℕ) : ℕ :=
  Nat.add
    (Nat.div
      (Nat.add
        (Nat.add
          (Nat.add
            (Nat.add (Nat.mul ((f + 1) * (f + 3)) (nodeWord N lit a s (f + 4)))
              (Nat.mul (4 * (f + 1)) (nodeWord N lit a s (f + 2))))
            (Nat.mul mid (Nat.sub (2 ^ 64) (nodeWord N lit a s f))))
          (Nat.mul (4 * (f - 1)) (Nat.sub (2 ^ 64) (nodeWord N lit a s (f - 2)))))
        (Nat.mul ((f - 1) * (f - 3)) (nodeWord N lit a s (f - 4))))
      (2 ^ 22))
    (Nat.mul
      (Nat.sub (slopeWeightMax M)
        ((f + 1) * (f + 3) + 4 * (f + 1) + mid + 4 * (f - 1) + (f - 1) * (f - 3)))
      (2 ^ 41))

/-- The number of the slope of the divergence of the radial mode `m` at the node `a π/(2N)`, on
the grid `2⁻⁴⁰` for sixteen times the slope, with the offset `slopeWeightMax M * 2^41`, for
`m ≤ M`: `slopeCoefOf` at the frequency `f = 2m+1` of the cosines for the first column and
`f = 2m+2` of the sines for the later ones, with the middle weight `2f² + 14`. For the sine
mode `m = 0` the word `t(f-4) = sin(-2β)` is `-t(f)` and its weight is `-1`: the middle weight
is `21`, and the natural product `(f-1)(f-3)` is zero. For the cosine modes `m = 0` and `m = 1`
the weights of the words below the frequency `1` are zero. -/
def slopeCoef (N M lit a : ℕ) (first : Bool) (m : ℕ) : ℕ :=
  cond first
    (slopeCoefOf N M lit a 0 (2 * m + 1) (2 * (2 * m + 1) ^ 2 + 14))
    (slopeCoefOf N M lit a 1 (2 * m + 2)
      (Nat.sub (2 * (2 * m + 2) ^ 2 + 14) (cond (Nat.beq m 0) 1 0)))

/-! ### The rounded first stages of the two triples -/

/-- The number of the term `k` of the first stage of the row `c` of the triple `t` at the node
`a π/(2N)`. Triple `0` (`t = 0`): `flowCoef`, of the sine modes for the swirl (`c = 2`), and for
the radial rows (`c = 0`, and `c = 1`, which is not used) of the later columns for `k < M` and
of the first column for `k ≥ M`. Triple `1` (any other `t`): `slopeCoef` for `c = 1`, with the
same split at `k = M`, and the numbers `stageCoef` of the mass stage at `last = false` for
`c = 0` and `c = 2`. -/
def gradientCoef (N M lit a t c k : ℕ) : ℕ :=
  cond (Nat.beq t 0)
    (cond (Nat.beq c 2) (flowCoef N M lit a false k)
      (cond (Nat.blt k M) (flowCoef N M lit a false k) (flowCoef N M lit a true (Nat.sub k M))))
    (cond (Nat.beq c 1)
      (cond (Nat.blt k M) (slopeCoef N M lit a false k) (slopeCoef N M lit a true (Nat.sub k M)))
      (stageCoef N M lit a false c k))

/-- The offset of the numbers of the first stage of the row `c` of the triple `t`:
`(4M+10) 2^52` for the three rows of triple `0`, `slopeWeightMax M * 2^41` for the slope row
(`c = 1` of triple `1`), and `2^53` for the rows `c = 0` and `c = 2` of triple `1`, as in the
mass stage. -/
def gradientOffset (M t c : ℕ) : ℕ :=
  cond (Nat.beq t 0) (stageOffset M false true)
    (cond (Nat.beq c 1) (Nat.mul (slopeWeightMax M) (2 ^ 41)) (stageOffset M false false))

/-- The first stage of the row `c` of the triple `t` of a stored odd field with `M` radial modes
at the node `a π/(2N)`, in slots of width `w`, rounded by `2^r` into 127-bit slots. With the
column sums `A`, `C` of the radial and the swirl array and data numerators on the grid `2^-D`,
a slot stands for: triple `0`, `c = 0`: `2^(D+53) (2A - Div A)`; `c = 1`: the same row, not
used, since its matrix is zero; `c = 2`: `2^(D+53) (2C - Div C)`. Triple `1`, `c = 0`:
`2^(D+52) A`; `c = 1`: `2^(D+44) d (Div A)`; `c = 2`: `2^(D+52) C`. The rows `c = 0` and `c = 2`
of triple `1` have the count, the offset, the numbers and the data of
`stage w r N M lit a false rad sw c`. The data rows are `stageData` and their number is
`stageCount` for every row. -/
def gradientStage (w r N M lit a : ℕ) (rad sw : ℕ → ℕ) (t c : ℕ) : ℕ :=
  roundRow w r (packedRowCombination w 150 (stageCount M c) (gradientOffset M t c)
    (gradientCoef N M lit a t c) (stageData w M rad sw c))

/-- The rounded first-stage row of the triple `t`, field `j` and component `c` at the `β` row
`a` of the trapezoid rule with `N` intervals (index `2a` of the words of the rule `2N`), for
fields with `M` radial modes. No row is special: the row `N` is `β = π/2` with the same
numbers. Twin of `rowStage`. -/
def gradientRowStage (w r N M lit : ℕ) (rad sw : ℕ → ℕ → ℕ) (t j c a : ℕ) : ℕ :=
  gradientStage w r (2 * N) M lit (2 * a) (rad j) (sw j) t c

/-! ### The integer matrices of the two triples -/

/-- The diagonal entry `l` of the matrix of the row `A` of triple `1`:
`((2l+1)(2l+2) - 2) 2^195 / (4l+3)` rounded down, plus one, so that it is above
`2^195 (μ_l - 2) / (4l+3)`. -/
def tangentialDiag (l : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul ((2 * l + 1) * (2 * l + 2) - 2) (2 ^ 195)) (4 * l + 3)) 1

/-- The entry `(l, l')` of the matrix of the row `C` of triple `1`, for `2^195` times
`2(l+1)(l'+1) (m_|l-l'| + m_(l+l'+2)) + ∑ 1/(2j+1)` over `|l-l'| ≤ j < l+l'+2`, with
`m_k = 1/(1-4k²)`. The first part is `2(l+1)(l'+1) 2^195 (4s²-2) / (4s²-1)` on the diagonal and
minus `2(l+1)(l'+1) 2^195 (4d²+4s²-2) / ((4d²-1)(4s²-1))` off it, `d = |l-l'|`, `s = l+l'+2`,
each quotient rounded down. The second part is the slot `s` minus the slot `d` of the table `T`
of slots of width `204`, whose slot `k` is meant to hold `∑ j < k, 2^195 / (2j+1)` with every
quotient rounded down (`oddReciprocalCheck`). The diagonal is raised by `2¹⁶`. -/
def swirlTangentialEntry (T l l' : ℕ) : ℤ :=
  Int.add
    (cond (Nat.beq l l')
      (Int.ofNat (Nat.add
        (Nat.div (Nat.mul (2 * (l + 1) * (l' + 1) * 2 ^ 195) (4 * (l + l' + 2) ^ 2 - 2))
          (4 * (l + l' + 2) ^ 2 - 1))
        (2 ^ 16)))
      (Int.negOfNat (Nat.div
        (Nat.mul (2 * (l + 1) * (l' + 1) * 2 ^ 195)
          (4 * ((l - l') + (l' - l)) ^ 2 + 4 * (l + l' + 2) ^ 2 - 2))
        ((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1)))))
    (Int.sub (Int.ofNat (slot 204 (l + l' + 2) T))
      (Int.ofNat (slot 204 ((l - l') + (l' - l)) T)))

/-- The entry `(l, l')` of the integer matrix of the row `c` of the triple `t`. Triple `0`
(`t = 0`): twice `angularDiag 0 l` on the diagonal for `c = 0`, `swirlEntry` for `c = 2`, zero
for any other `c`. Triple `1` (any other `t`): `tangentialDiag l` on the diagonal for `c = 0`,
`angularDiag 1 l` on the diagonal for `c = 1`, `swirlTangentialEntry T` for any other `c`. -/
def gradientEntry (T t c l l' : ℕ) : ℤ :=
  cond (Nat.beq t 0)
    (cond (Nat.beq c 0) (cond (Nat.beq l l') (Int.ofNat (Nat.mul 2 (angularDiag 0 l))) 0)
      (cond (Nat.beq c 2) (swirlEntry l l') 0))
    (cond (Nat.beq c 0) (cond (Nat.beq l l') (Int.ofNat (tangentialDiag l)) 0)
      (cond (Nat.beq c 1) (cond (Nat.beq l l') (Int.ofNat (angularDiag 1 l)) 0)
        (swirlTangentialEntry T l l')))

/-- The packed column `l'` of the integer matrix of the row `c` of the triple `t`: the signed
slot `149 - l` of width `massWidth` holds `gradientEntry T t c l l'`. Twin of `massCol`. -/
def gradientCol (T t c l' : ℕ) : ℕ :=
  biasedPack massWidth 150 fun k ↦ gradientEntry T t c (Nat.sub 149 k) l'

/-! ### The table of the sums of odd reciprocals -/

/-- The pair of `∑ j < k, 2^e / (2j+1)`, every quotient rounded down, and of the packing of
these sums for the indices below `k` in slots of width `204`. One pass, for compiled code. -/
def oddReciprocalPrefix (e : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := oddReciprocalPrefix e k
    (p.1 + 2 ^ e / (2 * k + 1), p.2 + (p.1 <<< (204 * k)))

/-- The table of the sums of odd reciprocals: `n` slots of width `204`, the slot `k` holding
`∑ j < k, 2^e / (2j+1)` with every quotient rounded down, so the slot `0` is `0`. Compiled code
computes it once. It proves nothing: the kernel tests a table with `oddReciprocalCheck`. -/
def oddReciprocalPack (e n : ℕ) : ℕ := (oddReciprocalPrefix e n).2

/-- **The check of a table of sums of odd reciprocals.** The slot `0` of width `204` of `T` is
`0`, and for every `k < n - 1` the slot `k + 1` is the slot `k` plus `2^e / (2k+1)` rounded
down. -/
def oddReciprocalCheck (e n T : ℕ) : Bool :=
  Nat.beq (slot 204 0 T) 0 &&
    natAll (Nat.sub n 1) fun k ↦
      Nat.beq (slot 204 (k + 1) T) (Nat.add (slot 204 k T) (Nat.div (2 ^ e) (2 * k + 1)))

/-! ### The partial sums of a batch of rows -/

/-- The weight of the `β` row `a` of the trapezoid rule with `N` intervals on `[0, π/2]`,
without the factor `π/(4N)`, half the step `π/(2N)`: `1` at the two ends `a = 0` and `a = N`,
`2` inside, and `0` past the end, so that the last batch of rows may run past the row `N`. -/
def trapezoidRowWeight (N a : ℕ) : ℕ :=
  cond (Nat.beq a 0) 1 (cond (Nat.beq a N) 1 (cond (Nat.blt a N) 2 0))

/-- The weighted partial sum of the gradient rows of the fields `i`, `j` over the `β` rows
`a₀ ≤ a < a₀ + cnt`: the partial sum of triple `0` plus `2²⁰` times the partial sum of triple
`1`, with the weights `trapezoidRowWeight N`, for fields with `M` radial modes on the rule with
`N` intervals. For data on the grid `2^-D` it is on the grid `2^-(2(D-r)+195)`. -/
def gradientPartialOf (T N M lit : ℕ) (rad sw : ℕ → ℕ → ℕ) (w r a₀ cnt i j : ℕ) : ℤ :=
  weightedRowPartialOf (trapezoidRowWeight N) (gradientRowStage w r N M lit rad sw 0)
      (gradientCol T 0) a₀ cnt i j +
    2 ^ 20 * weightedRowPartialOf (trapezoidRowWeight N) (gradientRowStage w r N M lit rad sw 1)
      (gradientCol T 1) a₀ cnt i j

/-! ### The stored values, for compiled code -/

/-- The 450 packed columns of the triple `t` as one array, entry `150 c + l'`, so that compiled
code computes every column once. -/
def gradientColArr (T t : ℕ) : Array ℕ :=
  Array.ofFn (n := 450) fun q ↦ gradientCol T t (q.val / 150) (q.val % 150)

/-- The partial sums of `n` fields over the `β` rows `a₀ ≤ a < a₀ + cnt` as one array, entry
`n i + j`, from the row weights `wt`, the rows `X t j c a` of the two triples and the arrays of
their columns: the array of triple `0` plus `2²⁰` times the array of triple `1`. -/
@[noinline] def gradientPartialArrOf (n : ℕ) (wt : ℕ → ℕ) (X : ℕ → ℕ → ℕ → ℕ → ℕ)
    (cols₀ cols₁ : Array ℕ) (a₀ cnt : ℕ) : Array ℤ :=
  rowPartialStep n
    (weightedRowPartialArr n wt (X 0) (fun c l' ↦ cols₀.getD (150 * c + l') 0) a₀ cnt)
    (weightedRowPartialArr n wt (X 1) (fun c l' ↦ cols₁.getD (150 * c + l') 0) a₀ cnt)
    (2 ^ 20)

/-- The partial sums of the gradient rows of `n` fields over the `β` rows `a₀ ≤ a < a₀ + cnt`
as one array, entry `n i + j`, with the columns of the two triples computed once. Its entries
are meant to be those of `gradientPartialOf`; nothing is proved about it, since its output is
tested by `rowPartialCheckOf`. -/
def gradientPartialArr (n T N M lit : ℕ) (rad sw : ℕ → ℕ → ℕ) (w r a₀ cnt : ℕ) : Array ℤ :=
  gradientPartialArrOf n (trapezoidRowWeight N) (gradientRowStage w r N M lit rad sw)
    (gradientColArr T 0) (gradientColArr T 1) a₀ cnt

end NavierStokes.Nonuniqueness.Exact.OddFields
