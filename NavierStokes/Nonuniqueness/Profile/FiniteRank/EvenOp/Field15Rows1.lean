/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 15, rows 0 to 96

The node tests of the tested `β` rows `0 ≤ a ≤ 96` of the stored even field 15 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 15 with `0 ≤ a ≤ 96`. -/
def field15Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 4, 28028886987500234752), (2, 4, 27821984253577492480), (4, 4, 27205537307089889280),
  (6, 4, 26194018869793888256), (8, 4, 24812231915565008896), (10, 4, 23214162750582450176),
  (12, 4, 21852095378340689920), (14, 4, 20698522064163584000), (16, 4, 19654333823008458752),
  (18, 4, 18640163038194415616), (20, 4, 17607888253855045632), (22, 4, 16538341499309510656),
  (24, 4, 15459028428738048000), (28, 12, 14834898234699558912), (32, 12, 14269267103773855744),
  (36, 12, 13422286084801890304), (40, 12, 11962962525762895872), (44, 12, 10127146342942871552),
  (48, 4, 8319863303380456448), (54, 4, 6487177860681090048), (60, 4, 7202491528852101120),
  (66, 4, 6588800232265452544), (72, 2, 6248586066824506368), (78, 6, 5246591461214189568),
  (84, 6, 3585955651060317696), (90, 6, 3998977364975937536), (96, 6, 4100782431757833216)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `15` in `field15Rows1`, with `0 ≤ a ≤ 96`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field15Rows1_all : field15Rows1.all (evenOpRowCheck 15) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
