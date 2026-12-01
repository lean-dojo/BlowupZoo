/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PairPolynomial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# The residual at a node as a polynomial

Written by `Computation/Residual/generate-node-formula.py`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The residual component `0` at a node, in the variables `y 0, …, y 29`. -/
noncomputable def residualFormula0 (κ₁ κ₂ : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let st := y 2
  let ct := y 3
  let U0 := y 4
  let dbU0 := y 5
  let dbbU0 := y 6
  let dtU0 := y 7
  let qU0 := y 8
  let RDD := y 10
  let dtRDD := y 11
  let U1 := y 12
  let PDD := y 16
  let dtPDD := y 17
  let U2 := y 19
  let P := y 27
  let dbP := y 28
  (-(1 / 2) * (sb * cb * U0 + sb ^ 2 * dbU0) +
      κ₁ * (sb * cb * U0 * (cb * dbU0 - sb * U0) + cb * (U1 * dtU0 - U1 * U1 - U2 * U2)) -
      κ₂ * (-3 * sb * cb ^ 3 * U0 + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * dbU0 +
        sb * cb ^ 3 * dbbU0) -
      κ₂ * cb * (2 * ct * RDD + st * dtRDD - 2 * qU0 - 4 * ct * PDD - 2 * st * dtPDD) -
      κ₁ * (sb * cb * dbP - sb ^ 2 * P))

/-- The residual component `1` at a node, in the variables `y 0, …, y 29`. -/
noncomputable def residualFormula1 (κ₁ κ₂ : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let st := y 2
  let ct := y 3
  let U0 := y 4
  let dtqU0 := y 9
  let U1 := y 12
  let dbU1 := y 13
  let dbbU1 := y 14
  let dtU1 := y 15
  let PDD := y 16
  let dtPDD := y 17
  let dttPDD := y 18
  let U2 := y 19
  let SD := y 23
  let dtP := y 29
  (-(1 / 2) * (sb * cb * U1 + sb ^ 2 * dbU1) +
      κ₁ * (sb * cb * U0 * (cb * dbU1 - sb * U1) + cb * (U1 * dtU1 + U1 * U0 - ct * U2 * SD)) -
      κ₂ * (-3 * sb * cb ^ 3 * U1 + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * dbU1 +
        sb * cb ^ 3 * dbbU1) -
      κ₂ * cb * (-2 * st * PDD + 3 * ct * dtPDD + st * dttPDD + 2 * dtqU0) -
      κ₁ * dtP)

/-- The residual component `2` at a node, in the variables `y 0, …, y 29`. -/
noncomputable def residualFormula2 (κ₁ κ₂ : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let st := y 2
  let ct := y 3
  let U0 := y 4
  let U1 := y 12
  let U2 := y 19
  let dbU2 := y 20
  let dbbU2 := y 21
  let dtU2 := y 22
  let SD := y 23
  let SDD := y 24
  let dtSDD := y 25
  let dttSDD := y 26
  (-(1 / 2) * (sb * cb * U2 + sb ^ 2 * dbU2) +
      κ₁ * (sb * cb * U0 * (cb * dbU2 - sb * U2) + cb * (U1 * dtU2 + U2 * U0 + ct * SD * U1)) -
      κ₂ * (-3 * sb * cb ^ 3 * U2 + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * dbU2 +
        sb * cb ^ 3 * dbbU2) -
      κ₂ * cb * (-2 * st * SDD + 3 * ct * dtSDD + st * dttSDD))

/-- The integer polynomial `968 ·` component `0` at scale `22`, as monomials. -/
def residualMonomials0 : List PairMonomial :=
  [⟨false, 4, [0, 0, 1, 1, 5]⟩,
    ⟨true, 44, [0, 0, 1, 4, 4]⟩,
    ⟨true, 484, [0, 0, 5]⟩,
    ⟨false, 44, [0, 0, 27]⟩,
    ⟨false, 6, [0, 1, 1, 1, 4]⟩,
    ⟨true, 2, [0, 1, 1, 1, 6]⟩,
    ⟨false, 44, [0, 1, 1, 4, 5]⟩,
    ⟨true, 484, [0, 1, 4]⟩,
    ⟨true, 44, [0, 1, 28]⟩,
    ⟨true, 4, [1, 1, 1, 1, 5]⟩,
    ⟨true, 2, [1, 2, 11]⟩,
    ⟨false, 4, [1, 2, 17]⟩,
    ⟨true, 4, [1, 3, 10]⟩,
    ⟨false, 8, [1, 3, 16]⟩,
    ⟨false, 44, [1, 7, 12]⟩,
    ⟨false, 4, [1, 8]⟩,
    ⟨true, 44, [1, 12, 12]⟩,
    ⟨true, 44, [1, 19, 19]⟩]

/-- The integer polynomial `968 ·` component `1` at scale `22`, as monomials. -/
def residualMonomials1 : List PairMonomial :=
  [⟨false, 4, [0, 0, 1, 1, 13]⟩,
    ⟨true, 44, [0, 0, 1, 4, 12]⟩,
    ⟨true, 484, [0, 0, 13]⟩,
    ⟨false, 6, [0, 1, 1, 1, 12]⟩,
    ⟨true, 2, [0, 1, 1, 1, 14]⟩,
    ⟨false, 44, [0, 1, 1, 4, 13]⟩,
    ⟨true, 484, [0, 1, 12]⟩,
    ⟨true, 4, [1, 1, 1, 1, 13]⟩,
    ⟨false, 4, [1, 2, 16]⟩,
    ⟨true, 2, [1, 2, 18]⟩,
    ⟨true, 6, [1, 3, 17]⟩,
    ⟨true, 44, [1, 3, 19, 23]⟩,
    ⟨false, 44, [1, 4, 12]⟩,
    ⟨true, 4, [1, 9]⟩,
    ⟨false, 44, [1, 12, 15]⟩,
    ⟨true, 44, [29]⟩]

/-- The integer polynomial `968 ·` component `2` at scale `22`, as monomials. -/
def residualMonomials2 : List PairMonomial :=
  [⟨false, 4, [0, 0, 1, 1, 20]⟩,
    ⟨true, 44, [0, 0, 1, 4, 19]⟩,
    ⟨true, 484, [0, 0, 20]⟩,
    ⟨false, 6, [0, 1, 1, 1, 19]⟩,
    ⟨true, 2, [0, 1, 1, 1, 21]⟩,
    ⟨false, 44, [0, 1, 1, 4, 20]⟩,
    ⟨true, 484, [0, 1, 19]⟩,
    ⟨true, 4, [1, 1, 1, 1, 20]⟩,
    ⟨false, 4, [1, 2, 24]⟩,
    ⟨true, 2, [1, 2, 26]⟩,
    ⟨false, 44, [1, 3, 12, 23]⟩,
    ⟨true, 6, [1, 3, 25]⟩,
    ⟨false, 44, [1, 4, 19]⟩,
    ⟨false, 44, [1, 12, 22]⟩]

/-- Straight-line pair code for `968 · 2 ^ 674` times component `0`, with the variables `x v`
on the scales `2 ^ 62` (`v < 4`) and `2 ^ 244`. -/
def residualPair0 (x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (4 * 2 ^ 182, 0)
  let b0_0m0 := pairMul b0_0 (x 0)
  let b0_0m0m1 := pairMul b0_0m0 (x 0)
  let b0_0m0m1m2 := pairMul b0_0m0m1 (x 1)
  let b0_0m0m1m2m3 := pairMul b0_0m0m1m2 (x 1)
  let b0_1 : ℕ × ℕ := (0, 484 * 2 ^ 306)
  let b0_1m0 := pairMul b0_1 (x 0)
  let b0_1m0m1 := pairMul b0_1m0 (x 0)
  let b0_2 : ℕ × ℕ := (0, 4 * 2 ^ 182)
  let b0_2m0 := pairMul b0_2 (x 1)
  let b0_2m0m1 := pairMul b0_2m0 (x 1)
  let b0_2m0m1m2 := pairMul b0_2m0m1 (x 1)
  let b0_2m0m1m2m3 := pairMul b0_2m0m1m2 (x 1)
  let b0s0 := pairAdd b0_0m0m1m2m3 b0_1m0m1
  let b0s1 := pairAdd b0s0 b0_2m0m1m2m3
  let t0 := pairMul (b0s1) (x 5)
  let b1_0 : ℕ × ℕ := (0, 44 * 2 ^ 0)
  let b1_0m0 := pairMul b1_0 (x 0)
  let b1_0m0m1 := pairMul b1_0m0 (x 0)
  let b1_0m0m1m2 := pairMul b1_0m0m1 (x 1)
  let t1 := pairMul (pairMul (b1_0m0m1m2) (x 4)) (x 4)
  let b2_0 : ℕ × ℕ := (44 * 2 ^ 306, 0)
  let b2_0m0 := pairMul b2_0 (x 0)
  let b2_0m0m1 := pairMul b2_0m0 (x 0)
  let t2 := pairMul (b2_0m0m1) (x 27)
  let b3_0 : ℕ × ℕ := (6 * 2 ^ 182, 0)
  let b3_0m0 := pairMul b3_0 (x 0)
  let b3_0m0m1 := pairMul b3_0m0 (x 1)
  let b3_0m0m1m2 := pairMul b3_0m0m1 (x 1)
  let b3_0m0m1m2m3 := pairMul b3_0m0m1m2 (x 1)
  let b3_1 : ℕ × ℕ := (0, 484 * 2 ^ 306)
  let b3_1m0 := pairMul b3_1 (x 0)
  let b3_1m0m1 := pairMul b3_1m0 (x 1)
  let b3s0 := pairAdd b3_0m0m1m2m3 b3_1m0m1
  let t3 := pairMul (b3s0) (x 4)
  let b4_0 : ℕ × ℕ := (0, 2 * 2 ^ 182)
  let b4_0m0 := pairMul b4_0 (x 0)
  let b4_0m0m1 := pairMul b4_0m0 (x 1)
  let b4_0m0m1m2 := pairMul b4_0m0m1 (x 1)
  let b4_0m0m1m2m3 := pairMul b4_0m0m1m2 (x 1)
  let t4 := pairMul (b4_0m0m1m2m3) (x 6)
  let b5_0 : ℕ × ℕ := (44 * 2 ^ 0, 0)
  let b5_0m0 := pairMul b5_0 (x 0)
  let b5_0m0m1 := pairMul b5_0m0 (x 1)
  let b5_0m0m1m2 := pairMul b5_0m0m1 (x 1)
  let t5 := pairMul (pairMul (b5_0m0m1m2) (x 4)) (x 5)
  let b6_0 : ℕ × ℕ := (0, 44 * 2 ^ 306)
  let b6_0m0 := pairMul b6_0 (x 0)
  let b6_0m0m1 := pairMul b6_0m0 (x 1)
  let t6 := pairMul (b6_0m0m1) (x 28)
  let b7_0 : ℕ × ℕ := (0, 2 * 2 ^ 306)
  let b7_0m0 := pairMul b7_0 (x 1)
  let t7 := pairMul (pairMul (b7_0m0) (x 2)) (x 11)
  let b8_0 : ℕ × ℕ := (4 * 2 ^ 306, 0)
  let b8_0m0 := pairMul b8_0 (x 1)
  let t8 := pairMul (pairMul (b8_0m0) (x 2)) (x 17)
  let b9_0 : ℕ × ℕ := (0, 4 * 2 ^ 306)
  let b9_0m0 := pairMul b9_0 (x 1)
  let t9 := pairMul (pairMul (b9_0m0) (x 3)) (x 10)
  let b10_0 : ℕ × ℕ := (8 * 2 ^ 306, 0)
  let b10_0m0 := pairMul b10_0 (x 1)
  let t10 := pairMul (pairMul (b10_0m0) (x 3)) (x 16)
  let b11_0 : ℕ × ℕ := (44 * 2 ^ 124, 0)
  let b11_0m0 := pairMul b11_0 (x 1)
  let t11 := pairMul (pairMul (b11_0m0) (x 7)) (x 12)
  let b12_0 : ℕ × ℕ := (4 * 2 ^ 368, 0)
  let b12_0m0 := pairMul b12_0 (x 1)
  let t12 := pairMul (b12_0m0) (x 8)
  let b13_0 : ℕ × ℕ := (0, 44 * 2 ^ 124)
  let b13_0m0 := pairMul b13_0 (x 1)
  let t13 := pairMul (pairMul (b13_0m0) (x 12)) (x 12)
  let b14_0 : ℕ × ℕ := (0, 44 * 2 ^ 124)
  let b14_0m0 := pairMul b14_0 (x 1)
  let t14 := pairMul (pairMul (b14_0m0) (x 19)) (x 19)
  let s0 := pairAdd t0 t1
  let s1 := pairAdd s0 t2
  let s2 := pairAdd s1 t3
  let s3 := pairAdd s2 t4
  let s4 := pairAdd s3 t5
  let s5 := pairAdd s4 t6
  let s6 := pairAdd s5 t7
  let s7 := pairAdd s6 t8
  let s8 := pairAdd s7 t9
  let s9 := pairAdd s8 t10
  let s10 := pairAdd s9 t11
  let s11 := pairAdd s10 t12
  let s12 := pairAdd s11 t13
  let s13 := pairAdd s12 t14
  s13

/-- Straight-line pair code for `968 · 2 ^ 674` times component `1`, with the variables `x v`
on the scales `2 ^ 62` (`v < 4`) and `2 ^ 244`. -/
def residualPair1 (x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (4 * 2 ^ 182, 0)
  let b0_0m0 := pairMul b0_0 (x 0)
  let b0_0m0m1 := pairMul b0_0m0 (x 0)
  let b0_0m0m1m2 := pairMul b0_0m0m1 (x 1)
  let b0_0m0m1m2m3 := pairMul b0_0m0m1m2 (x 1)
  let b0_1 : ℕ × ℕ := (0, 484 * 2 ^ 306)
  let b0_1m0 := pairMul b0_1 (x 0)
  let b0_1m0m1 := pairMul b0_1m0 (x 0)
  let b0_2 : ℕ × ℕ := (0, 4 * 2 ^ 182)
  let b0_2m0 := pairMul b0_2 (x 1)
  let b0_2m0m1 := pairMul b0_2m0 (x 1)
  let b0_2m0m1m2 := pairMul b0_2m0m1 (x 1)
  let b0_2m0m1m2m3 := pairMul b0_2m0m1m2 (x 1)
  let b0s0 := pairAdd b0_0m0m1m2m3 b0_1m0m1
  let b0s1 := pairAdd b0s0 b0_2m0m1m2m3
  let t0 := pairMul (b0s1) (x 13)
  let b1_0 : ℕ × ℕ := (0, 44 * 2 ^ 0)
  let b1_0m0 := pairMul b1_0 (x 0)
  let b1_0m0m1 := pairMul b1_0m0 (x 0)
  let b1_0m0m1m2 := pairMul b1_0m0m1 (x 1)
  let b1_1 : ℕ × ℕ := (44 * 2 ^ 124, 0)
  let b1_1m0 := pairMul b1_1 (x 1)
  let b1s0 := pairAdd b1_0m0m1m2 b1_1m0
  let t1 := pairMul (pairMul (b1s0) (x 4)) (x 12)
  let b2_0 : ℕ × ℕ := (6 * 2 ^ 182, 0)
  let b2_0m0 := pairMul b2_0 (x 0)
  let b2_0m0m1 := pairMul b2_0m0 (x 1)
  let b2_0m0m1m2 := pairMul b2_0m0m1 (x 1)
  let b2_0m0m1m2m3 := pairMul b2_0m0m1m2 (x 1)
  let b2_1 : ℕ × ℕ := (0, 484 * 2 ^ 306)
  let b2_1m0 := pairMul b2_1 (x 0)
  let b2_1m0m1 := pairMul b2_1m0 (x 1)
  let b2s0 := pairAdd b2_0m0m1m2m3 b2_1m0m1
  let t2 := pairMul (b2s0) (x 12)
  let b3_0 : ℕ × ℕ := (0, 2 * 2 ^ 182)
  let b3_0m0 := pairMul b3_0 (x 0)
  let b3_0m0m1 := pairMul b3_0m0 (x 1)
  let b3_0m0m1m2 := pairMul b3_0m0m1 (x 1)
  let b3_0m0m1m2m3 := pairMul b3_0m0m1m2 (x 1)
  let t3 := pairMul (b3_0m0m1m2m3) (x 14)
  let b4_0 : ℕ × ℕ := (44 * 2 ^ 0, 0)
  let b4_0m0 := pairMul b4_0 (x 0)
  let b4_0m0m1 := pairMul b4_0m0 (x 1)
  let b4_0m0m1m2 := pairMul b4_0m0m1 (x 1)
  let t4 := pairMul (pairMul (b4_0m0m1m2) (x 4)) (x 13)
  let b5_0 : ℕ × ℕ := (4 * 2 ^ 306, 0)
  let b5_0m0 := pairMul b5_0 (x 1)
  let t5 := pairMul (pairMul (b5_0m0) (x 2)) (x 16)
  let b6_0 : ℕ × ℕ := (0, 2 * 2 ^ 306)
  let b6_0m0 := pairMul b6_0 (x 1)
  let t6 := pairMul (pairMul (b6_0m0) (x 2)) (x 18)
  let b7_0 : ℕ × ℕ := (0, 6 * 2 ^ 306)
  let b7_0m0 := pairMul b7_0 (x 1)
  let t7 := pairMul (pairMul (b7_0m0) (x 3)) (x 17)
  let b8_0 : ℕ × ℕ := (0, 44 * 2 ^ 62)
  let b8_0m0 := pairMul b8_0 (x 1)
  let t8 := pairMul (pairMul (pairMul (b8_0m0) (x 3)) (x 19)) (x 23)
  let b9_0 : ℕ × ℕ := (0, 4 * 2 ^ 368)
  let b9_0m0 := pairMul b9_0 (x 1)
  let t9 := pairMul (b9_0m0) (x 9)
  let b10_0 : ℕ × ℕ := (44 * 2 ^ 124, 0)
  let b10_0m0 := pairMul b10_0 (x 1)
  let t10 := pairMul (pairMul (b10_0m0) (x 12)) (x 15)
  let b11_0 : ℕ × ℕ := (0, 44 * 2 ^ 430)
  let t11 := pairMul (b11_0) (x 29)
  let s0 := pairAdd t0 t1
  let s1 := pairAdd s0 t2
  let s2 := pairAdd s1 t3
  let s3 := pairAdd s2 t4
  let s4 := pairAdd s3 t5
  let s5 := pairAdd s4 t6
  let s6 := pairAdd s5 t7
  let s7 := pairAdd s6 t8
  let s8 := pairAdd s7 t9
  let s9 := pairAdd s8 t10
  let s10 := pairAdd s9 t11
  s10

/-- Straight-line pair code for `968 · 2 ^ 674` times component `2`, with the variables `x v`
on the scales `2 ^ 62` (`v < 4`) and `2 ^ 244`. -/
def residualPair2 (x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (4 * 2 ^ 182, 0)
  let b0_0m0 := pairMul b0_0 (x 0)
  let b0_0m0m1 := pairMul b0_0m0 (x 0)
  let b0_0m0m1m2 := pairMul b0_0m0m1 (x 1)
  let b0_0m0m1m2m3 := pairMul b0_0m0m1m2 (x 1)
  let b0_1 : ℕ × ℕ := (0, 484 * 2 ^ 306)
  let b0_1m0 := pairMul b0_1 (x 0)
  let b0_1m0m1 := pairMul b0_1m0 (x 0)
  let b0_2 : ℕ × ℕ := (0, 4 * 2 ^ 182)
  let b0_2m0 := pairMul b0_2 (x 1)
  let b0_2m0m1 := pairMul b0_2m0 (x 1)
  let b0_2m0m1m2 := pairMul b0_2m0m1 (x 1)
  let b0_2m0m1m2m3 := pairMul b0_2m0m1m2 (x 1)
  let b0s0 := pairAdd b0_0m0m1m2m3 b0_1m0m1
  let b0s1 := pairAdd b0s0 b0_2m0m1m2m3
  let t0 := pairMul (b0s1) (x 20)
  let b1_0 : ℕ × ℕ := (0, 44 * 2 ^ 0)
  let b1_0m0 := pairMul b1_0 (x 0)
  let b1_0m0m1 := pairMul b1_0m0 (x 0)
  let b1_0m0m1m2 := pairMul b1_0m0m1 (x 1)
  let b1_1 : ℕ × ℕ := (44 * 2 ^ 124, 0)
  let b1_1m0 := pairMul b1_1 (x 1)
  let b1s0 := pairAdd b1_0m0m1m2 b1_1m0
  let t1 := pairMul (pairMul (b1s0) (x 4)) (x 19)
  let b2_0 : ℕ × ℕ := (6 * 2 ^ 182, 0)
  let b2_0m0 := pairMul b2_0 (x 0)
  let b2_0m0m1 := pairMul b2_0m0 (x 1)
  let b2_0m0m1m2 := pairMul b2_0m0m1 (x 1)
  let b2_0m0m1m2m3 := pairMul b2_0m0m1m2 (x 1)
  let b2_1 : ℕ × ℕ := (0, 484 * 2 ^ 306)
  let b2_1m0 := pairMul b2_1 (x 0)
  let b2_1m0m1 := pairMul b2_1m0 (x 1)
  let b2s0 := pairAdd b2_0m0m1m2m3 b2_1m0m1
  let t2 := pairMul (b2s0) (x 19)
  let b3_0 : ℕ × ℕ := (0, 2 * 2 ^ 182)
  let b3_0m0 := pairMul b3_0 (x 0)
  let b3_0m0m1 := pairMul b3_0m0 (x 1)
  let b3_0m0m1m2 := pairMul b3_0m0m1 (x 1)
  let b3_0m0m1m2m3 := pairMul b3_0m0m1m2 (x 1)
  let t3 := pairMul (b3_0m0m1m2m3) (x 21)
  let b4_0 : ℕ × ℕ := (44 * 2 ^ 0, 0)
  let b4_0m0 := pairMul b4_0 (x 0)
  let b4_0m0m1 := pairMul b4_0m0 (x 1)
  let b4_0m0m1m2 := pairMul b4_0m0m1 (x 1)
  let t4 := pairMul (pairMul (b4_0m0m1m2) (x 4)) (x 20)
  let b5_0 : ℕ × ℕ := (4 * 2 ^ 306, 0)
  let b5_0m0 := pairMul b5_0 (x 1)
  let t5 := pairMul (pairMul (b5_0m0) (x 2)) (x 24)
  let b6_0 : ℕ × ℕ := (0, 2 * 2 ^ 306)
  let b6_0m0 := pairMul b6_0 (x 1)
  let t6 := pairMul (pairMul (b6_0m0) (x 2)) (x 26)
  let b7_0 : ℕ × ℕ := (44 * 2 ^ 62, 0)
  let b7_0m0 := pairMul b7_0 (x 1)
  let t7 := pairMul (pairMul (pairMul (b7_0m0) (x 3)) (x 12)) (x 23)
  let b8_0 : ℕ × ℕ := (0, 6 * 2 ^ 306)
  let b8_0m0 := pairMul b8_0 (x 1)
  let t8 := pairMul (pairMul (b8_0m0) (x 3)) (x 25)
  let b9_0 : ℕ × ℕ := (44 * 2 ^ 124, 0)
  let b9_0m0 := pairMul b9_0 (x 1)
  let t9 := pairMul (pairMul (b9_0m0) (x 12)) (x 22)
  let s0 := pairAdd t0 t1
  let s1 := pairAdd s0 t2
  let s2 := pairAdd s1 t3
  let s3 := pairAdd s2 t4
  let s4 := pairAdd s3 t5
  let s5 := pairAdd s4 t6
  let s6 := pairAdd s5 t7
  let s7 := pairAdd s6 t8
  let s8 := pairAdd s7 t9
  s8

/-- The component-0 monomial list evaluates to 968 times its residual formula at inverse scale
`1/22` and inverse squared scale `1/484`. -/
theorem pairPolyValue_residualMonomials0 (y : ℕ → ℝ) :
    pairPolyValue residualMonomials0 y = 968 * residualFormula0 (1 / 22) (1 / 484) y := by
  simp only [pairPolyValue, residualMonomials0, residualFormula0, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false,
    Bool.cond_true]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The pair code of component `0` evaluates the integer polynomial: its value is
`968 · 2 ^ 674` times the component at the scaled variables. -/
theorem pairValue_residualPair0 (x : ℕ → ℕ × ℕ) :
    ((pairValue (residualPair0 x) : ℤ) : ℝ) = 968 * 2 ^ 674 * residualFormula0 (1 / 22) (1 / 484)
      (fun v ↦ (pairValue (x v) : ℝ) / 2 ^ (if v < 4 then 62 else 244)) := by
  simp only [residualPair0, pairValue_pairAdd, pairValue_pairMul]
  simp only [residualFormula0, pairValue]
  norm_num
  ring

/-- The component-1 monomial list evaluates to 968 times its residual formula at inverse scale
`1/22` and inverse squared scale `1/484`. -/
theorem pairPolyValue_residualMonomials1 (y : ℕ → ℝ) :
    pairPolyValue residualMonomials1 y = 968 * residualFormula1 (1 / 22) (1 / 484) y := by
  simp only [pairPolyValue, residualMonomials1, residualFormula1, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false,
    Bool.cond_true]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The pair code of component `1` evaluates the integer polynomial: its value is
`968 · 2 ^ 674` times the component at the scaled variables. -/
theorem pairValue_residualPair1 (x : ℕ → ℕ × ℕ) :
    ((pairValue (residualPair1 x) : ℤ) : ℝ) = 968 * 2 ^ 674 * residualFormula1 (1 / 22) (1 / 484)
      (fun v ↦ (pairValue (x v) : ℝ) / 2 ^ (if v < 4 then 62 else 244)) := by
  simp only [residualPair1, pairValue_pairAdd, pairValue_pairMul]
  simp only [residualFormula1, pairValue]
  norm_num
  ring

/-- The component-2 monomial list evaluates to 968 times its residual formula at inverse scale
`1/22` and inverse squared scale `1/484`. -/
theorem pairPolyValue_residualMonomials2 (y : ℕ → ℝ) :
    pairPolyValue residualMonomials2 y = 968 * residualFormula2 (1 / 22) (1 / 484) y := by
  simp only [pairPolyValue, residualMonomials2, residualFormula2, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false,
    Bool.cond_true]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The pair code of component `2` evaluates the integer polynomial: its value is
`968 · 2 ^ 674` times the component at the scaled variables. -/
theorem pairValue_residualPair2 (x : ℕ → ℕ × ℕ) :
    ((pairValue (residualPair2 x) : ℤ) : ℝ) = 968 * 2 ^ 674 * residualFormula2 (1 / 22) (1 / 484)
      (fun v ↦ (pairValue (x v) : ℝ) / 2 ^ (if v < 4 then 62 else 244)) := by
  simp only [residualPair2, pairValue_pairAdd, pairValue_pairMul]
  simp only [residualFormula2, pairValue]
  norm_num
  ring

end NavierStokes.SpectralProfile
