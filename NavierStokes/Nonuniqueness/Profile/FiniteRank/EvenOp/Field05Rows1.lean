/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 5, rows 0 to 108

The node tests of the tested `β` rows `0 ≤ a ≤ 108` of the stored even field 5 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 5 with `0 ≤ a ≤ 108`. -/
def field05Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 4, 19778939714107201536), (4, 4, 19667849192027789312), (8, 4, 19333899402664089600),
  (12, 4, 18782547695091361792), (16, 4, 18028543927683352576), (20, 4, 17522904135095105536),
  (24, 2, 17399448642174556160), (28, 6, 17477429722619211776), (32, 6, 17651066021257134080),
  (36, 6, 17838423787539472384), (40, 6, 17991902686999220224), (44, 6, 18084432141129250816),
  (48, 6, 18087892390235310080), (52, 6, 17980423790125520896), (56, 6, 17748768422020022272),
  (60, 6, 17383872545190086656), (64, 6, 16880162630675259392), (68, 6, 16238615939537987584),
  (72, 3, 15521331997932812288), (76, 9, 14686115044934363136), (80, 9, 13688027956112699392),
  (84, 9, 12754218132931321856), (88, 9, 11656130544096540672), (92, 9, 10628163797076092928),
  (96, 3, 9555839807930216448), (102, 3, 7973343107439732736), (108, 3, 6488310501187002368)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `5` in `field05Rows1`, with `0 ≤ a ≤ 108`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field05Rows1_all : field05Rows1.all (evenOpRowCheck 5) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
