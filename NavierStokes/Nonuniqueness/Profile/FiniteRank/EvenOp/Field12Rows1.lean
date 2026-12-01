/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 12, rows 0 to 72

The node tests of the tested `β` rows `0 ≤ a ≤ 72` of the stored even field 12 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 12 with `0 ≤ a ≤ 72`. -/
def field12Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 3, 23024867591986403328), (2, 3, 22894749085860112384), (4, 3, 22506225987660875776),
  (6, 3, 21866160379459786752), (8, 3, 20986686223622080512), (10, 3, 19884283455470405632),
  (12, 3, 18787548026295822336), (14, 3, 17895842745262170112), (16, 3, 17140663070564667392),
  (18, 3, 16457967240629274624), (20, 3, 15805332232217333760), (22, 3, 15160752219168413696),
  (24, 1, 14526373387051902976), (28, 4, 13427952422087127040), (32, 4, 12885626133675853824),
  (36, 4, 12523253279080984576), (40, 4, 11826637071061977088), (44, 4, 10731983273432559616),
  (48, 2, 9348917968436254720), (52, 6, 7845896785594828800), (56, 6, 6534562126753345536),
  (60, 6, 5481841475077157888), (64, 6, 4860135143226790912), (68, 6, 5358071717611058176),
  (72, 3, 5281422104083311616)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `12` in `field12Rows1`, with `0 ≤ a ≤ 72`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field12Rows1_all : field12Rows1.all (evenOpRowCheck 12) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
