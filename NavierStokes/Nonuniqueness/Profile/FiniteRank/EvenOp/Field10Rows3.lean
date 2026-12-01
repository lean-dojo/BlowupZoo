/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 10, rows 270 to 444

The node tests of the tested `β` rows `270 ≤ a ≤ 444` of the stored even field 10 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 10 with `270 ≤ a ≤ 444`. -/
def field10Rows3 : List (ℕ × ℕ × ℕ) := [
  (270, 9, 2994989575017339904), (276, 9, 1954211139240541696), (282, 9, 2154470319051017984),
  (288, 9, 1700835654634150144), (294, 9, 1777079517721138176), (300, 9, 1512792098661775360),
  (306, 9, 1269785203436850688), (312, 9, 874267354827163904), (318, 9, 571783503568170432),
  (324, 9, 370804835607645248), (330, 9, 241231548920814176), (336, 9, 157802787015504608),
  (342, 9, 104484965796944944), (348, 9, 69928500960349528), (354, 9, 46858616134812560),
  (360, 9, 31245599135758216), (366, 9, 20804628154063304), (372, 9, 13995259701407538),
  (378, 9, 9579246556419632), (384, 9, 6640629309201437), (390, 9, 4653382214323808),
  (396, 9, 3289073287362666), (402, 9, 2342386130737236), (408, 9, 1677574536830732),
  (414, 9, 1207437221719017), (420, 9, 871920177378904), (426, 9, 631618916287825),
  (432, 9, 458030049120597), (438, 9, 332773903916835), (444, 9, 241452017768929)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `10` in `field10Rows3`, with `270 ≤ a ≤ 444`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field10Rows3_all : field10Rows3.all (evenOpRowCheck 10) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
