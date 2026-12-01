/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness
public import NavierStokes.Nonuniqueness.Exact.Statement.UnstableProfile

/-!
# A profile for Section 2.2: the profile of the existing proof

## Motivation

Does any profile satisfy the hypotheses that Section 2.2 of Hou, Wang and Yang
(arXiv:2509.25116v3, pp. 16-20) starts from? If none did, every theorem about
`Exact.UnstableProfile` would be empty.

## The idea

The existing proof of this level constructs a profile of PDEAtlas's type,
`NavierStokes.Nonuniqueness.unstableProfile`: the smooth exact profile near the refined candidate
of March 2026, with its Riesz pressure and the angular datum of that candidate. Forgetting that
its datum is axisymmetric gives a profile in the sense of Section 2.2.

## Main results

* `levelProfile` (**one example**): the profile of level 8 as an `Exact.UnstableProfile`.
* `nonempty_unstableProfile`: the type `Exact.UnstableProfile` is not empty.

## Relations

`levelProfile` is `UnstableProfile.ofAxisymmetric` applied to
`NavierStokes.Nonuniqueness.unstableProfile`. This module imports all of level 8; the modules
that state and prove Section 2.2 do not import it.

## What stays open

This is the profile of the existing proof, not the profile of the paper's own data of November
2026. The rate (1.13), `UnstableProfile.FarFieldRate`, is not proved for it here; it is
`farFieldRate_levelProfile` (`Exact/Regularity/LevelProfile.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **The profile of the existing proof of level 8**, as a profile in the sense of Section 2.2:
the smooth exact profile near the refined candidate, without the symmetry of its datum. -/
def levelProfile : UnstableProfile :=
  UnstableProfile.ofAxisymmetric Nonuniqueness.unstableProfile

/-- There is a profile with the hypotheses of Section 2.2. -/
theorem nonempty_unstableProfile : Nonempty UnstableProfile :=
  ⟨levelProfile⟩

end NavierStokes.Nonuniqueness.Exact
