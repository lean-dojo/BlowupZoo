/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.LevelProfile
public import NavierStokes.Nonuniqueness.Exact.LerayHopfFamily

/-!
# Theorem 1 by Section 2 of the paper, for the profile of the existing proof

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Theorem 1 (p. 1) and Section 2
(pp. 9-20).

## Motivation

`exists_lerayHopfFamily_of_weak` proves Theorem 1 from a weak profile with an unstable weak
eigenpair. Is there one? For the data of November 2026 `November.exists_profileEigenpair` gives one,
from the numbers of Section 4.5. The existing proof of this level certifies a profile and an
eigenpair for the data of March 2026. Does Section 2 of the paper, as it is formalized here, give
Theorem 1 from them with no hypothesis?

## The idea

Yes. The existing proof has a divergence-free correction `U ∈ H¹` of its candidate `Ū` such that
`Ū + U` is a weak profile, and an unstable weak eigenpair of the linearization at `Ū + U`. The
candidate has the profile clauses of Assumption 1, and its angular datum commutes with the
rotations about the third axis. So `exists_lerayHopfFamily_of_weak` applies. Proposition 3 makes the
profile smooth and gives the bounds that Section 2.2 uses, the far field of `Ū` gives the datum
`A` with (1.8), and Section 2.2 builds the solutions from the fixed points of all unstable modes,
with a datum cut off by a Bogovskii operator. The rate (1.13) of Proposition 4 is not needed
here; `exists_profileEigenpair_level` has it.

## Main results

* `exists_lerayHopfFamily_level` (**one example**: the data of March 2026; no hypothesis): a
  Bogovskii operator, a radius and a sequence of solutions with Theorem 1 and its last sentence, for
  the far field of the candidate of the existing proof.

## Relations

Uses `exists_lerayHopfFamily_of_weak`, `ApproximateSolution.Profile.of_candidate`, and of level 8
`nonuniquenessCertificates`, `exactProfile_spec_of_exists`, `frozenCandidate_scale_pos` and
`angularDatum_axisymmetric`.
`exists_profileEigenpair_level` is Theorem 2 for the same profile and eigenpair. So the premises of
`exists_lerayHopfFamily_of_weak` hold together. `scripts/AssemblyRelations.lean` proves level 8's
`NavierStokes.Nonuniqueness.exists_lerayHopfFamily` again from this theorem.
`exists_lerayHopfFamily_bogovskii` at level 8's `unstableProfile` has the same statement; there the
bounds of the profile are those of the existing proof, here they are those of Proposition 3.

## What stays open

The profile and the eigenpair are those of the existing proof, which finds them by its own
route, and the data are those of March 2026. Propositions 1 and 2 along the route of the paper,
for the data of November 2026, give `November.exists_lerayHopfFamily_bogovskii`
(`Exact/Candidates/Nonuniqueness.lean`), with no hypothesis.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **Theorem 1 of Hou, Wang and Yang by Section 2 of the paper, for the profile of the existing
proof** (arXiv:2509.25116v3, p. 1), with no hypothesis. There are a Bogovskii operator `B` of
the shells, a radius `R ⩾ 1` and a sequence of pairwise distinct suitable Leray–Hopf solutions on
`ℝ³ × [0, 1]` with the datum `u_loc = χ u_in - B(∇χ·u_in)`, where `u_in(x) = |x|⁻¹ A(x/|x|)` is
the far field of the candidate of March 2026, with every other clause of the printed theorem,
and none of them satisfies the condition (1.3) of Prodi and Serrin on any `[0, T)`.

The exact profile and its unstable eigenpair are those that the existing proof certifies. The
steps from there are the paper's: Proposition 3, then Section 2.2. -/
theorem exists_lerayHopfFamily_level :
    ∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (R : ℝ) (u : ℕ → ℝ → ℝ^3 → ℝ^3),
      IsBogovskiiShell B ∧ 1 ≤ R ∧
      LerayHopfFamily (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • angularDatum x) R) u ∧
      ∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n) := by
  have hsplit := nonuniquenessCertificates.exists_isExactCorrectionSplit
  obtain ⟨hdiv, -, -, hweak, -⟩ := exactProfile_spec_of_exists hsplit
  obtain ⟨μ, hμ, v, hv, hdv, -, heig⟩ := nonuniquenessCertificates.exists_unstable_eigen hsplit
  exact exists_lerayHopfFamily_of_weak
    (ApproximateSolution.Profile.of_candidate frozenCandidate frozenCandidate_scale_pos)
    angularDatum_axisymmetric hdiv hweak ⟨μ, hμ, v, hv, hdv, heig⟩

end NavierStokes.Nonuniqueness.Exact
