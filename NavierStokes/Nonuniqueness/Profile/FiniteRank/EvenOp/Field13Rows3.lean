/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 13, rows 348 to 522

The node tests of the tested `β` rows `348 ≤ a ≤ 522` of the stored even field 13 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 13 with `348 ≤ a ≤ 522`. -/
def field13Rows3 : List (ℕ × ℕ × ℕ) := [
  (348, 9, 8926854796450289), (354, 9, 5531853944880647), (360, 9, 3645569242098582),
  (366, 9, 2561882298927467), (372, 9, 1887827378536356), (378, 9, 1436617913597840),
  (384, 9, 1192068602572342), (390, 9, 1019913037347166), (396, 9, 870114069505702),
  (402, 9, 739790825336031), (408, 9, 626399148050887), (414, 9, 528118921140357),
  (420, 9, 443154077201047), (426, 9, 370710527653912), (432, 9, 308710674363392),
  (438, 9, 255093677694330), (444, 9, 209786052240306), (450, 9, 171772299190285),
  (456, 9, 139018218590771), (462, 9, 112255295341323), (468, 9, 89943547796219),
  (474, 9, 70984132063150), (480, 9, 55632984995061), (486, 9, 43273278660293),
  (492, 9, 33154611645491), (498, 9, 25024875529563), (504, 9, 18721555127558),
  (510, 9, 13778849131468), (516, 9, 9910448203686), (522, 9, 7049043769655)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `13` in `field13Rows3`, with `348 ≤ a ≤ 522`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field13Rows3_all : field13Rows3.all (evenOpRowCheck 13) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
