/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientFourth
public import NavierStokes.Nonuniqueness.Exact.Compensation.Programs

/-!
# The programs of the tests of (4.71) inside the ball

## Motivation

Inside the ball the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) is about
`G + Q`: the symmetric part of the frame matrix of `∇Ū`, stored at the nodes of a mesh in `β`
and `θ`, plus the compensation matrix, whose certificate has the nodes of another mesh, uniform
in `tan β`. The smallest eigenvalue of the sum has a room of `10⁻³` only, and each matrix alone
has second derivatives of several thousands. Which tests on the stored numbers bound the sum
without new tables of `G`?

## The idea

On one cell of the mesh of `G` the matrix `G` is close to a polynomial of degree two in each
variable, its model: the bilinear interpolant of the four corner values plus
`B₀ (β - a)(β - a - h) / 2 + B₁ (θ - c)(θ - c - h) / 2`, where `B₀`, `B₁` are the means over
the corners of the second differences across and along the rows. The model can be evaluated
anywhere, so the tests run at the nodes of the mesh of `Q`: at a line `tan β = I / 5632` and an
angular node `k π / (2 nθ)` near the cell, Sylvester's criterion for `model + Q + σ`.

With the local coordinates `r`, `s` of the point in the cell (`0` and `1` at its sides) and
`r' = r + 2`, `s' = s + 2`, eight times the model of an entry is
`c₀ + c₁ r' + c₂ s' + c₃ r' s' + c₄ r'² + c₅ s'²`, with integer combinations `cₐ` of twelve
slots of the entry (`cellCoef`, with the offset `2^520` so that they are natural numbers). The
point enters through the six monomials (`monomial`), natural numbers for
`r' = R / 2^p` and `s' = S / nθ`. The coordinate `R` of a line comes from a stored number `ρ`
with `ρ / 2^p ≈ arctan(I / 5632) · 2820 / π`, which a separate check ties to the line.

A cell has three more groups of tests, for each entry: the second differences at its four
corners are close to their mean (`devLe`), the mean is bounded, and the derivative of the
model in `r` is bounded, so that the error of `ρ` does not matter.

## Main results

Definitions only (scope: all rows of slots of `512` bits, all setups of `Q`).

* `cellCoef`, `cornerSum`, `thetaSum`, `cellCoefAt`: the coefficients of the model.
* `devLe`, `cellEntryCheck`: the tests of a cell for one entry.
* `monomial`, `monomialSum`, `entryValue`, `pointScale`, `pointBias`, `pointTest`: the test at
  a point.
* `InnerBand`, `rowRead`, `lineTest`, `innerRow`: the tests of a row of cells.

## Relations

`thetaAt` of `Compensation/GradientFourth.lean` reads the rows of `G` with their reflections,
`Setup.value` of `Compensation/Programs.lean` gives the rows of `Q` on a line, and SymLean's
`sylvester3SlotCheck`, `biasedAbs`, `natAll`, `chunkSlot` do the rest. What passing tests
prove is in `Compensation/InnerChecks.lean`. `modelTest` of `ExactCert/Strain/InnerNodes.lean`
is `innerRow` for the November bands, and the modules `Inner000`, … run it.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Compensation

open CAS.Numerics NavierStokes.SpectralProfile

/-! ### The coefficients of the model of a cell -/

/-- The offset of the stored coefficients of a cell: `2^520`. -/
def cellOffset : ℕ := Nat.pow 2 520

/-- **The coefficients of the model of an entry on a cell**, with the offset `off`. The
arguments are the slots of the four corners `x₀₀, x₁₀, x₀₁, x₁₁` (row, then node), their sum
`g`, the sum `u` of the four slots one row below and above the cell, and the sum `v` of the four
slots one node before and after it. With `B₀ = u - g`, `B₁ = v - g` the coefficient `a` is the
offset plus
`72 x₀₀ - 48 x₁₀ - 48 x₀₁ + 32 x₁₁ + 6 B₀ + 6 B₁`, `24 (x₁₀ - x₀₀) + 16 (x₀₁ - x₁₁) - 5 B₀`,
`24 (x₀₁ - x₀₀) + 16 (x₁₀ - x₁₁) - 5 B₁`, `8 (x₁₁ - x₁₀ - x₀₁ + x₀₀)`, `B₀`, `B₁`. -/
def cellCoef (off x₀₀ x₁₀ x₀₁ x₁₁ g u v : ℕ) (a : ℕ) : ℕ :=
  pick6
    (Nat.sub (Nat.add (Nat.add off (Nat.add (Nat.mul 72 x₀₀) (Nat.mul 32 x₁₁)))
        (Nat.mul 6 (Nat.add u v)))
      (Nat.add (Nat.mul 48 (Nat.add x₁₀ x₀₁)) (Nat.mul 12 g)))
    (Nat.sub (Nat.add (Nat.add off (Nat.add (Nat.mul 24 x₁₀) (Nat.mul 16 x₀₁)))
        (Nat.mul 5 g))
      (Nat.add (Nat.add (Nat.mul 24 x₀₀) (Nat.mul 16 x₁₁)) (Nat.mul 5 u)))
    (Nat.sub (Nat.add (Nat.add off (Nat.add (Nat.mul 24 x₀₁) (Nat.mul 16 x₁₀)))
        (Nat.mul 5 g))
      (Nat.add (Nat.add (Nat.mul 24 x₀₀) (Nat.mul 16 x₁₁)) (Nat.mul 5 v)))
    (Nat.sub (Nat.add off (Nat.mul 8 (Nat.add x₁₁ x₀₀))) (Nat.mul 8 (Nat.add x₁₀ x₀₁)))
    (Nat.sub (Nat.add off u) g)
    (Nat.sub (Nat.add off v) g) a

/-- The sum of the four slots of two rows read by `rJ`, `rC` at the two nodes of the cell `n`
(a reader takes the node index plus `2`): the four corners of the cell for its own two rows,
and the four slots one row below and one row above the cell for the rows next to it. -/
def cornerSum (rJ rC : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.add (Nat.add (rJ (Nat.add n 2)) (rC (Nat.add n 2)))
    (Nat.add (rJ (Nat.add n 3)) (rC (Nat.add n 3)))

/-- The sum of the four slots one node before and one node after the cell `n`. -/
def thetaSum (rJ rC : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.add (Nat.add (rJ (Nat.add n 1)) (rJ (Nat.add n 4)))
    (Nat.add (rC (Nat.add n 1)) (rC (Nat.add n 4)))

/-- The coefficients of the model of an entry on the cell `n` of the rows read by `rJ`, `rC`,
with the rows below and above read by `rA`, `rD`. -/
def cellCoefAt (rA rJ rC rD : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  cellCoef cellOffset (rJ (Nat.add n 2)) (rC (Nat.add n 2)) (rJ (Nat.add n 3))
    (rC (Nat.add n 3)) (cornerSum rJ rC n) (cornerSum rA rD n) (thetaSum rJ rC n)

/-! ### The tests of a cell for one entry -/

/-- The test `|4 (a + c - 2 m) - (u - g)| ≤ H`: four times the second difference of `a`, `m`,
`c` against the sum `u - g` of the four second differences of the cell. -/
def devLe (H a m c g u : ℕ) : Bool :=
  Nat.ble (biasedAbs (Nat.add (Nat.mul 8 m) u) (Nat.add (Nat.mul 4 (Nat.add a c)) g)) H

/-- **The tests of a cell for one entry.** The second differences across the rows at the four
corners are within `Hβ / 4` of their mean, those along the rows within `Hθ / 4` of theirs; the
two sums of second differences are at most `Cβ`, `Cθ`; and
`|c₁| + 5 |c₃| + 11 |c₄| ≤ L` for the coefficients of the model. -/
def cellEntryCheck (Hβ Hθ Cβ Cθ L : ℕ) (rA rJ rC rD : ℕ → ℕ) (n : ℕ) : Bool :=
  devLe Hβ (rA (Nat.add n 2)) (rJ (Nat.add n 2)) (rC (Nat.add n 2)) (cornerSum rJ rC n)
      (cornerSum rA rD n) &&
    devLe Hβ (rJ (Nat.add n 2)) (rC (Nat.add n 2)) (rD (Nat.add n 2)) (cornerSum rJ rC n)
      (cornerSum rA rD n) &&
    devLe Hβ (rA (Nat.add n 3)) (rJ (Nat.add n 3)) (rC (Nat.add n 3)) (cornerSum rJ rC n)
      (cornerSum rA rD n) &&
    devLe Hβ (rJ (Nat.add n 3)) (rC (Nat.add n 3)) (rD (Nat.add n 3)) (cornerSum rJ rC n)
      (cornerSum rA rD n) &&
    devLe Hθ (rJ (Nat.add n 1)) (rJ (Nat.add n 2)) (rJ (Nat.add n 3)) (cornerSum rJ rC n)
      (thetaSum rJ rC n) &&
    devLe Hθ (rJ (Nat.add n 2)) (rJ (Nat.add n 3)) (rJ (Nat.add n 4)) (cornerSum rJ rC n)
      (thetaSum rJ rC n) &&
    devLe Hθ (rC (Nat.add n 1)) (rC (Nat.add n 2)) (rC (Nat.add n 3)) (cornerSum rJ rC n)
      (thetaSum rJ rC n) &&
    devLe Hθ (rC (Nat.add n 2)) (rC (Nat.add n 3)) (rC (Nat.add n 4)) (cornerSum rJ rC n)
      (thetaSum rJ rC n) &&
    Nat.ble (biasedAbs (cornerSum rJ rC n) (cornerSum rA rD n)) Cβ &&
    Nat.ble (biasedAbs (cornerSum rJ rC n) (thetaSum rJ rC n)) Cθ &&
    Nat.ble
      (Nat.add (biasedAbs cellOffset (cellCoefAt rA rJ rC rD n 1))
        (Nat.add (Nat.mul 5 (biasedAbs cellOffset (cellCoefAt rA rJ rC rD n 3)))
          (Nat.mul 11 (biasedAbs cellOffset (cellCoefAt rA rJ rC rD n 4))))) L

/-! ### The test at a point -/

/-- The six monomials `1, r', s', r' s', r'², s'²` of a point with `r' = R / Dr`,
`s' = S / Ds`, times `Dr² Ds²`. -/
def monomial (Dr Ds R S : ℕ) (a : ℕ) : ℕ :=
  pick6 (Nat.mul (Nat.mul Dr Dr) (Nat.mul Ds Ds)) (Nat.mul (Nat.mul R Dr) (Nat.mul Ds Ds))
    (Nat.mul (Nat.mul S Ds) (Nat.mul Dr Dr)) (Nat.mul (Nat.mul R S) (Nat.mul Dr Ds))
    (Nat.mul (Nat.mul R R) (Nat.mul Ds Ds)) (Nat.mul (Nat.mul S S) (Nat.mul Dr Dr)) a

/-- The sum of the six monomials. -/
def monomialSum (m : ℕ → ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (m 0) (m 1)) (Nat.add (m 2) (m 3))) (Nat.add (m 4) (m 5))

/-- The value of an entry at a point, with offsets: `∑ₐ cₐ mₐ + Z v` for the coefficients `c` of
the model, the monomials `m` of the point, and the slot `v` of the row of `Q` with the factor
`Z` between the two scales. -/
def entryValue (c m : ℕ → ℕ) (Z v : ℕ) : ℕ :=
  Nat.add
    (Nat.add (Nat.add (Nat.mul (c 0) (m 0)) (Nat.mul (c 1) (m 1)))
      (Nat.add (Nat.mul (c 2) (m 2)) (Nat.mul (c 3) (m 3))))
    (Nat.add (Nat.add (Nat.mul (c 4) (m 4)) (Nat.mul (c 5) (m 5))) (Nat.mul Z v))

/-- The factor between the scale of the model at a point, `8 Dr² Ds² · 44 · 2^430`, and the
scale `2^208` of the values of `Q`: `8 Dr² Ds² · 44 · 2^222`. -/
def pointScale (m : ℕ → ℕ) : ℕ := Nat.mul (Nat.mul 8 (m 0)) (Nat.mul 44 (Nat.pow 2 222))

/-- The bias of the value of an entry at a point: the offsets of the six coefficients, the
biases of the corner slots in the constant coefficient, and the bias of the slot of `Q`. -/
def pointBias (m : ℕ → ℕ) : ℕ :=
  Nat.add
    (Nat.add (Nat.mul cellOffset (monomialSum m)) (Nat.mul (Nat.mul 8 (slotBias 512)) (m 0)))
    (Nat.mul (pointScale m) (slotBias 256))

/-- **The test at a point**: Sylvester's criterion for `model + Q + σ I`, on the scale
`8 Dr² Ds² · 44 · 2^430`. `coef e` are the coefficients of the model of the entry `e`, `m` the
monomials of the point, `v₀, …, v₅` the slots of the six rows of `Q` at the point, and `σ` the
shift on the scale `44 · 2^430`. -/
def pointTest (σ : ℕ) (coef : ℕ → ℕ → ℕ) (m : ℕ → ℕ) (v₀ v₁ v₂ v₃ v₄ v₅ : ℕ) : Bool :=
  sylvester3SlotCheck (pointBias m)
    (Nat.add (entryValue (coef 0) m (pointScale m) v₀) (Nat.mul (Nat.mul 8 (m 0)) σ))
    (entryValue (coef 1) m (pointScale m) v₁) (entryValue (coef 2) m (pointScale m) v₂)
    (Nat.add (entryValue (coef 3) m (pointScale m) v₃) (Nat.mul (Nat.mul 8 (m 0)) σ))
    (entryValue (coef 4) m (pointScale m) v₄)
    (Nat.add (entryValue (coef 5) m (pointScale m) v₅) (Nat.mul (Nat.mul 8 (m 0)) σ))

/-! ### The tests of a row of cells -/

/-- The data of a band of rows: the setup of `Q` with `cells + 1` angular nodes, the shift of
the tests at the points, and the bounds of the tests of the cells for each entry. -/
structure InnerBand where
  /-- The setup of the compensation matrix. -/
  setup : Setup
  /-- The number `nθ` of angular cells of the setup on the quarter period. -/
  cells : ℕ
  /-- The shift `σ` of the tests at the points, on the scale `44 · 2^430`. -/
  shift : ℕ
  /-- The bounds of `|4 δ - ∑ δ|` for the second differences across the rows. -/
  devBeta : ℕ → ℕ
  /-- The bounds of `|4 δ - ∑ δ|` for the second differences along the rows. -/
  devTheta : ℕ → ℕ
  /-- The bounds of the sums of the four second differences across the rows. -/
  curvBeta : ℕ → ℕ
  /-- The bounds of the sums of the four second differences along the rows. -/
  curvTheta : ℕ → ℕ
  /-- The bound of the derivative of the model in `r`: `|c₁| + 5 |c₃| + 11 |c₄|`. -/
  slope : ℕ
  /-- The bound of the gap of two consecutive lines, in units of `2⁻ᵖ` cells, plus `32`. -/
  width : ℕ
  /-- A lower bound of the lines of the band. -/
  firstLine : ℕ
  /-- An upper bound of the lines of the band. -/
  lastLine : ℕ

/-- The reader of the entry `e` of the row with the number `R` (six rows side by side): the
slot of the node `k - 2`, reflected beyond the two ends with the parity of the entry. -/
def rowRead (P R e k : ℕ) : ℕ := thetaAt P evenAtAxis evenAtEquator (packRow P R) e k

/-- **The tests on a line for a cell.** The line has the stored coordinate `ρ`; in the cell row
`j` its coordinate is `r' = (ρ + 2 · 2^p - j 2^p) / 2^p`, which has to lie in `[0, 5]`. The
angular nodes are `k = ⌊nθ n / P⌋ + d`, `d ≤ 4`, up to `⌈nθ (n + 1) / P⌉`, with
`s' = (P k + 2 nθ - nθ n) / nθ`, which has to lie in `[0, 5]`. At each of them the test at the
point passes, with the slots `k` of the six rows of `Q` on the line `I`. -/
def lineTest (B : InnerBand) (P p j : ℕ) (coef : ℕ → ℕ → ℕ) (n I ρ : ℕ) : Bool :=
  Nat.ble (Nat.mul j (Nat.pow 2 p)) (Nat.add ρ (Nat.mul 2 (Nat.pow 2 p))) &&
    Nat.ble (Nat.sub (Nat.add ρ (Nat.mul 2 (Nat.pow 2 p))) (Nat.mul j (Nat.pow 2 p)))
      (Nat.mul 5 (Nat.pow 2 p)) &&
    natAll 5 fun d ↦
      Nat.blt (Nat.div (Nat.add (Nat.mul B.cells (Nat.add n 1)) (Nat.sub P 1)) P)
          (Nat.add (Nat.div (Nat.mul B.cells n) P) d) ||
        (Nat.ble (Nat.mul B.cells n)
            (Nat.add (Nat.mul P (Nat.add (Nat.div (Nat.mul B.cells n) P) d))
              (Nat.mul 2 B.cells)) &&
          Nat.ble
            (Nat.sub (Nat.add (Nat.mul P (Nat.add (Nat.div (Nat.mul B.cells n) P) d))
              (Nat.mul 2 B.cells)) (Nat.mul B.cells n))
            (Nat.mul 5 B.cells) &&
          pointTest B.shift coef
            (monomial (Nat.pow 2 p) B.cells
              (Nat.sub (Nat.add ρ (Nat.mul 2 (Nat.pow 2 p))) (Nat.mul j (Nat.pow 2 p)))
              (Nat.sub (Nat.add (Nat.mul P (Nat.add (Nat.div (Nat.mul B.cells n) P) d))
                (Nat.mul 2 B.cells)) (Nat.mul B.cells n)))
            (chunkSlot 256 64 (Nat.add (Nat.div (Nat.mul B.cells n) P) d) (B.setup.value 0 I))
            (chunkSlot 256 64 (Nat.add (Nat.div (Nat.mul B.cells n) P) d) (B.setup.value 1 I))
            (chunkSlot 256 64 (Nat.add (Nat.div (Nat.mul B.cells n) P) d) (B.setup.value 2 I))
            (chunkSlot 256 64 (Nat.add (Nat.div (Nat.mul B.cells n) P) d) (B.setup.value 3 I))
            (chunkSlot 256 64 (Nat.add (Nat.div (Nat.mul B.cells n) P) d) (B.setup.value 4 I))
            (chunkSlot 256 64 (Nat.add (Nat.div (Nat.mul B.cells n) P) d) (B.setup.value 5 I)))

/-- **The tests of the cells `n₀ ≤ n < n₀ + cnt` of the row `j`.** `A`, `J`, `C`, `D` are the
numbers of the rows `j - 1`, `j`, `j + 1`, `j + 2` of the mesh of `G`, and `line q`, `hint q`,
`q < count`, are the lines of the mesh of `Q` for this row with their stored coordinates. The
lines increase and lie between the two bounds of the band. The first lies at or below the row
`j` and the last at or above the row `j + 1`, with `16` units of `2⁻ᵖ` to spare; for the row
`0` the first line may be the line `0` with the coordinate `0`. Two consecutive lines are at
most `B.width` apart. For every cell of the range the tests of the cell pass for the six
entries, the angular nodes of the cell are at most five, and the tests on every line pass. -/
def innerRow (B : InnerBand) (P p j count : ℕ) (line hint : ℕ → ℕ) (n₀ cnt A J C D : ℕ) :
    Bool :=
  (Nat.ble (Nat.add (hint 0) 16) (Nat.mul j (Nat.pow 2 p)) ||
      (Nat.beq j 0 && Nat.beq (line 0) 0 && Nat.beq (hint 0) 0)) &&
    Nat.ble (Nat.add (Nat.mul (Nat.add j 1) (Nat.pow 2 p)) 16) (hint (Nat.sub count 1)) &&
    Nat.ble B.firstLine (line 0) &&
    Nat.ble (line (Nat.sub count 1)) B.lastLine &&
    natAll (Nat.sub count 1) (fun q ↦
      Nat.blt (line q) (line (Nat.add q 1)) &&
        Nat.ble (Nat.add (Nat.sub (hint (Nat.add q 1)) (hint q)) 32) B.width) &&
    natAll cnt fun i ↦ natLet (Nat.add n₀ i) fun n ↦
      natAll 6 (fun e ↦
        cellEntryCheck (B.devBeta e) (B.devTheta e) (B.curvBeta e) (B.curvTheta e) B.slope
          (rowRead P A e) (rowRead P J e) (rowRead P C e) (rowRead P D e) n) &&
        Nat.ble (Nat.div (Nat.add (Nat.mul B.cells (Nat.add n 1)) (Nat.sub P 1)) P)
          (Nat.add (Nat.div (Nat.mul B.cells n) P) 4) &&
        natAll count fun q ↦
          lineTest B P p j
            (fun e ↦ cellCoefAt (rowRead P A e) (rowRead P J e) (rowRead P C e) (rowRead P D e) n)
            n (line q) (hint q)

end NavierStokes.Nonuniqueness.Exact.Compensation
