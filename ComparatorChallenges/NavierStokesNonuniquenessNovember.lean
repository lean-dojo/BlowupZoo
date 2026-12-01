/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import ComparatorChallenges.NavierStokesNonuniqueness

/-!
# Comparator challenge: nonuniqueness of suitable Leray–Hopf solutions, by the route of the paper

Theorem 1 (p. 1) of T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the
unforced incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3: there is a divergence-free
initial datum of compact support, smooth away from the origin and in `L^q` for every `q < 3`, with
infinitely many distinct suitable Leray–Hopf solutions on `ℝ³ × [0, 1]`, each smooth for positive
times and in `L^s([0, 1]; L^q(ℝ³))` whenever `q ≥ 2`, `s ≥ 1` and `3/q + 2/s > 1`.

The proposition is `NavierStokes.Nonuniqueness.Statement` of the statement file
`ComparatorChallenges/NavierStokesNonuniqueness.lean`, which this file imports. The definitions and
the readings (R1) to (R9) are the ones listed there; this file adds no definition and no reading.
It states the same proposition under a second name. As in that file, the last sentence of
Theorem 1, that the solutions just miss (1.3), is not part of the proposition;
`NavierStokesNonuniquenessExact` states it.

## Why a second name

The library proves the proposition twice. `NavierStokes.nonuniqueness`, which the first statement
file states, is the theorem of the first proof (`NavierStokes/Nonuniqueness.lean`), for the profile
and the unstable eigenpair that this proof certifies from its own stored data.
`NavierStokes.Nonuniqueness.Exact.November.nonuniqueness` is proved in
`NavierStokes/Nonuniqueness/Exact/` from the data that the authors published in November 2026. Its
profile and its unstable eigenpair are those of Theorem 2 (p. 4), by the route of the paper, from
the numerical bounds of Section 4.5.1, each with a certificate that Lean's kernel checks. The step
from an unstable profile to the solutions is the one of the first proof.

Comparator finds the theorem of a solution by the name that the statement file gives it, and the
module of the second theorem imports the module of `NavierStokes.nonuniqueness`. Under that name
Comparator would check the first proof again. So the second theorem has a name of its own here.
-/

@[expose] public section

/-- **Theorem 1 of Hou, Wang and Yang** (`NavierStokes.Nonuniqueness.Statement`), under the name of
the theorem that proves it from the data of November 2026 by the route of the paper. -/
theorem NavierStokes.Nonuniqueness.Exact.November.nonuniqueness :
    NavierStokes.Nonuniqueness.Statement := by
  sorry
