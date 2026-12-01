/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness
public import NavierStokes.Nonuniqueness.EndpointIntegrability
public import NavierStokes.Nonuniqueness.Exact.Leray.ProdiSerrin
public import NavierStokes.Nonuniqueness.Exact.Leray.Solution
public import NavierStokes.Nonuniqueness.Statement.Distinct
public import NavierStokes.Nonuniqueness.Statement.Suitable
public import NavierStokes.Nonuniqueness.TerminalRegularity
public import NavierStokes.Nonuniqueness.LerayHopfFamily
public import Upstream.PDEAtlas.Analysis.Evolution.Semigroup.Duhamel.AncientWeightedDecay
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.AncientFamily

/-!
# Theorem 1 for the solutions of the existing route, with its last sentence

## Motivation

"The existing route" is the proof of level 8: from an unstable profile `D` of PDEAtlas it builds
the datum `u_loc = localizedDatum (|x|⁻¹ A) R` and the velocities `physicalVelocity D R s`.

Level 8's `exists_lerayHopfFamily` says that a datum and a sequence of solutions with the clauses of
Theorem 1 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 1) exist. It does not say which they are.
The theorem ends with "They just miss the Prodi–Serrin condition that guarantees a unique solution,
see (1.3)". Level 8 reads this sentence in two halves. The first half is the clause on the
mixed norms. The second half says that the solutions do not satisfy (1.3), and level 8 proves
it from the uniqueness theorem of Prodi and Serrin, as a hypothesis. Which datum and which
solutions satisfy Theorem 1, and do they miss (1.3) without that hypothesis?

## The idea

The fields of the existing route are a case of the general construction: the explicit
decomposition of PDEAtlas is a localization, and its ancient corrections are corrections of it
(`UnstableProfile.Localization.isCorrection_ancientCorrection`). So Theorem 1 for the named
datum and the sequence of parameters `s = 1/(n+2)` is `Exact.lerayHopfFamily_of_isCorrection` at
this pair. Distinct parameters give corrections with different values at `τ = 0`.

For these fields the mixed norm of (1.3) is infinite on every interval `(0, T')`
(`eLpNorm_eLpNorm_velocitySlice_eq_top` of `Exact.Leray.ProdiSerrin`): near `t = 0` the `L^q`
norm of the field is at least a positive constant times `t^{-(1 - 3/q)/2}`. So the condition
`IsProdiSerrin` of level 8 fails for every admissible pair of exponents, and no uniqueness
theorem is needed. The infinite value is a divergent integral. It is not the value that Mathlib
gives to a function that is not measurable: each slice at `t > 0` is in `L^q` (PDEAtlas's
`memLp_velocitySlice_physicalVelocity`), and `t ↦ ‖u(t)‖_{L^q}` is measurable on `(0, 1]`
(level 8's `aestronglyMeasurable_eLpNorm_velocitySlice`).

## Main results

"Level 8's reading" of Theorem 1 is the structure `LerayHopfFamily` and the predicate
`IsProdiSerrin` of `NavierStokes.Nonuniqueness.LerayHopfFamily`, with finite exponents.

* `lerayHopfFamily_physicalVelocity` (**family**: PDEAtlas's fields, for all unstable profiles of
  PDEAtlas, all radii `R` at or above the threshold): level 8's `LerayHopfFamily u_loc u` for the
  named datum
  `u_loc = localizedDatum (|x|⁻¹ A) R` and the named sequence
  `u n = physicalVelocity D R (1/(n+2))`.
* `exists_lerayHopfFamily_not_isProdiSerrin` (**construction**: the datum and the sequence of level
  8's profile `unstableProfile` at its threshold radius): Theorem 1 in level 8's reading, and no
  solution of the sequence satisfies (1.3) on any interval `[0, T)`. No hypothesis.
* `isSuitableLerayHopf_physicalVelocity` (**family**: PDEAtlas's fields, for all unstable
  profiles of PDEAtlas, all radii `R` at or above the threshold, all parameters `s ∈ [0, 1]`):
  `physicalVelocity D R s` is a
  suitable Leray–Hopf solution in the sense of level 8, with the datum `u_loc`.
* `not_ae_eq_physicalVelocity` (**family**: PDEAtlas's fields, for all unstable profiles, all
  radii `R` at or above the threshold, all `s ≠ s'` in `[0, 1]`): the two solutions differ on a
  set of positive measure.
* `exists_solution_physicalVelocity` (**family**: PDEAtlas's fields, for all unstable profiles,
  all radii `R` at or above the threshold, all `s ∈ [0, 1]`): the solution object of PDEAtlas
  with the named datum, velocity and pressure.
* `not_isProdiSerrin_physicalVelocity` (**family**: PDEAtlas's fields, for all unstable profiles
  of PDEAtlas, all radii `R > 0`, all parameters `s`, all `T > 0`): the field
  `physicalVelocity D R s` does not satisfy
  the condition (1.3) of Prodi and Serrin, in the form `IsProdiSerrin` of level 8, with finite
  exponents as printed. The fields are the solutions of the existing route when `R` is at or
  above the threshold and `s ∈ [0, 1]`. For those this is the half "they miss (1.3)" of the
  last sentence of Theorem 1, without the uniqueness theorem of Prodi and Serrin.

## Relations

Each theorem here is the case of the explicit localization and the ancient corrections of a
general theorem: `exists_solution_of_isCorrection`, `isSuitableLerayHopf_of_isCorrection`,
`not_ae_eq_of_isCorrection`, `lerayHopfFamily_of_isCorrection` (`Exact.Leray.Solution`, every
localization and every correction) and `not_isProdiSerrin_of_tendsto` (`Exact.Leray.ProdiSerrin`,
every localization and every path that tends to zero in `H³` as `τ → -∞`). Uses
`UnstableProfile.Localization.isCorrection_ancientCorrection`,
`physicalVelocity_explicitLocalization`, PDEAtlas's `injOn_ancientCorrection_terminal`, the
staged `tendsto_norm_ancientLift_atBot`, and level 8's `LerayHopfFamily`, `IsProdiSerrin`,
`IsSuitableLerayHopf` and `unstableProfile`. No other module imports this one; the axiom
scripts do.

Level 8's `exists_lerayHopfFamily` is the first part of `exists_lerayHopfFamily_not_isProdiSerrin`.
Level 8's `LerayHopfFamily.not_isProdiSerrin` proves `¬IsProdiSerrin 1 (u n)` for every sequence
with `LerayHopfFamily`, from the uniqueness theorem of Prodi and Serrin as a hypothesis;
`Exact.not_isProdiSerrin_of_lerayHopfFamily` discharges the hypothesis with
`Exact.prodiSerrinUniqueness`. `exists_lerayHopfFamily_not_isProdiSerrin` proves it for one sequence
without the uniqueness theorem, and for every `T > 0`.

A profile of Section 2.2 with an axisymmetric datum is a profile of PDEAtlas
(`UnstableProfile.toAxisymmetric`, which fills the field `A_axisymmetric`), so the statements
for all profiles apply to it. PDEAtlas never uses the field `A_axisymmetric` of its
`UnstableProfile` in a proof: in PDEAtlas and level 8 its only occurrences are its definition
and the instance of level 8.

## What stays open

The uniqueness theorem of Prodi and Serrin is not used in this file. It is
`Exact.prodiSerrinUniqueness`, and with it `¬IsProdiSerrin 1 (u n)` holds for every sequence
with `LerayHopfFamily` (`Exact.not_isProdiSerrin_of_lerayHopfFamily`). Here the half "they miss
(1.3)" is proved for the solutions that level 8's proof constructs, for every `T > 0`. The words
"that guarantees a unique solution" are not a statement of this file; they are
`Exact.ae_eq_of_isProdiSerrin`.

There is no statement file for Theorem 1 with its last sentence: no file of
`ComparatorChallenges/` mentions `IsProdiSerrin`. The second part is joined to level 8's
`LerayHopfFamily`, not to the `Statement` that Comparator checks. The end points `(q, s) = (3, ∞)`
and `(∞, 2)` are outside (1.3) as printed and outside `IsProdiSerrin`.

Level 8's pages (the docstrings of `LerayHopfFamily.lean`, its README, the zoo entry and the proof
in words) still say that the second half of the last sentence is proved only under the uniqueness
theorem. They are not changed here.

Level 8's `Statement.of_unstableProfile` and `Statement.exists_lerayHopfFamily` do not return their
datum and sequence, so level 8's `exists_lerayHopfFamily` is not derived from the theorems here.
That needs an edit of level 8, which is not made.

The paper's own argument of Section 2.2, step by step, is in the other modules of this folder.
The datum of the solutions here is the explicit localization of PDEAtlas. Theorem 1 for the
Bogovskii localization of the paper and the fixed points of all unstable modes is
`Exact.exists_lerayHopfFamily_of_field_bogovskii`. The profile of
`exists_lerayHopfFamily_not_isProdiSerrin` is the one of level 8; whether it is the profile of the
paper's November data is not a statement of this file.
-/

@[expose] public section

open MeasureTheory Set Function Filter IncompressibleFlow PDE.Common PDE.Analysis.Evolution
open NavierStokes.Nonuniqueness.UnstableProfile
open scoped ENNReal

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **The solution object of one solution of the existing route.** Let `D` be an unstable
profile of PDEAtlas, `R` a radius at or above its threshold and `s ∈ [0, 1]`. Let `hu₀` be a
proof that the datum `u_loc = localizedDatum (|x|⁻¹ A) R` is divergence free in distributions.
Then there is a suitable Leray–Hopf solution in the sense of PDEAtlas with the datum `u_loc`,
horizon one, velocity `physicalVelocity D R s` and pressure `physicalPressure D R s`. It is the
case of `exists_solution_of_isCorrection` for the explicit localization and the ancient
correction. -/
theorem exists_solution_physicalVelocity (D : Nonuniqueness.UnstableProfile) {R : ℝ}
    (hR : D.ancientThreshold ≤ R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu₀ : DistributionallyDivergenceFree (localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) R)) :
    ∃ sol : SuitableLerayHopfSolution
        (unforcedProblem (localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) R) hu₀),
      sol.u = physicalVelocity D R s ∧ sol.p = physicalPressure D R s ∧ (sol.T : ℝ) = 1 := by
  have key := exists_solution_of_isCorrection _
    (Localization.isCorrection_ancientCorrection D hR hs)
  rw [Localization.physicalVelocity_explicitLocalization,
    Localization.physicalPressure_explicitLocalization] at key
  exact key

/-- **The solutions of the existing route are suitable Leray–Hopf solutions with the datum
`u_loc`** (Theorem 1 and Definition 1, for a named datum and named solutions). Let `D` be an
unstable profile of PDEAtlas, `R` a radius at or above its threshold and `s ∈ [0, 1]`. Then the
velocity `physicalVelocity D R s`, in the variables `(t, x)`, is a suitable Leray–Hopf solution
on `ℝ³ × [0, 1)` in the sense of level 8. Its initial datum is
`u_loc = localizedDatum (|x|⁻¹ A) R`. -/
theorem isSuitableLerayHopf_physicalVelocity (D : Nonuniqueness.UnstableProfile) {R : ℝ}
    (hR : D.ancientThreshold ≤ R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSuitableLerayHopf 1 (localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) R)
      (fun t x ↦ physicalVelocity D R s (timeSpaceCons t x)) := by
  have key := isSuitableLerayHopf_of_isCorrection _
    (Localization.isCorrection_ancientCorrection D hR hs)
  simp only [Localization.physicalVelocity_explicitLocalization] at key
  exact key

/-- **Two solutions of the existing route with different parameters are distinct** ("infinitely
many distinct", Theorem 1). Let `D` be an unstable profile of PDEAtlas and `R` a radius at or
above its threshold. For `s ≠ s'` in `[0, 1]` the velocities `physicalVelocity D R s` and
`physicalVelocity D R s'` differ on a set of positive measure of `[0, 1] × ℝ³`. It is the case
of `not_ae_eq_of_isCorrection`: the two ancient corrections have different values at `τ = 0`,
because PDEAtlas shows that the value at `τ = 0` determines the parameter. -/
theorem not_ae_eq_physicalVelocity (D : Nonuniqueness.UnstableProfile) {R : ℝ}
    (hR : D.ancientThreshold ≤ R) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hne : s ≠ s') :
    ¬uncurry (fun t x ↦ physicalVelocity D R s (timeSpaceCons t x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3)))]
      uncurry (fun t x ↦ physicalVelocity D R s' (timeSpaceCons t x)) := by
  have key := not_ae_eq_of_isCorrection _ (Localization.isCorrection_ancientCorrection D hR hs)
    (Localization.isCorrection_ancientCorrection D hR hs') fun h0 ↦ hne
      (injOn_ancientCorrection_terminal hR hs hs' (by simpa [ancientLift] using h0))
  simp only [Localization.physicalVelocity_explicitLocalization] at key
  exact key

/-- **Theorem 1 of Hou, Wang and Yang for a named datum and a named sequence of solutions**
(arXiv:2509.25116v3, p. 1), in level 8's reading. Let `D` be an unstable profile of PDEAtlas and
`R` a radius at or above its threshold. Then the datum `u_loc = localizedDatum (|x|⁻¹ A) R` and
the velocities `u n = physicalVelocity D R (1/(n+2))`, in the variables `(t, x)`, satisfy every
clause of level 8's `LerayHopfFamily`:

* the `u n` are pairwise distinct;
* each `u n` is a suitable Leray–Hopf solution with the datum `u_loc` and `T = 1`
  (Definition 1 and Remark 1, on `[0, 1)`);
* `u_loc` is divergence free, of compact support, smooth away from the origin and in `L^q` for
  `1 ≤ q < 3`;
* each `u n` is in `L^s([0, 1]; L^q(ℝ³))` for finite `q ≥ 2`, `s ≥ 1` with `3/q + 2/s > 1`;
* each `u n` is smooth on `(0, 1] × ℝ³`.

Level 8's `exists_lerayHopfFamily` says that some datum and some sequence exist. Here they are
named. No `u n` satisfies (1.3): `not_isProdiSerrin_physicalVelocity`. It is the case of
`lerayHopfFamily_of_isCorrection` for the explicit localization and the ancient corrections. -/
theorem lerayHopfFamily_physicalVelocity (D : Nonuniqueness.UnstableProfile) {R : ℝ}
    (hR : D.ancientThreshold ≤ R) :
    LerayHopfFamily (localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) R)
      (fun n t x ↦ physicalVelocity D R (1 / ((n : ℝ) + 2)) (timeSpaceCons t x)) := by
  have hmem (n : ℕ) : (1 / ((n : ℝ) + 2)) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have key := lerayHopfFamily_of_isCorrection
    (D.explicitLocalization R (one_pos.trans_le (D.one_le_ancientThreshold.trans hR)))
    (Uc := fun n ↦ ancientLift D.dichotomy.η (ancientCorrection D R (1 / ((n : ℝ) + 2))))
    (fun n ↦ Localization.isCorrection_ancientCorrection D hR (hmem n)) fun m n hmn ↦ by
      have h := injOn_ancientCorrection_terminal hR (hmem m) (hmem n)
        (by simpa [ancientLift] using hmn)
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul] at h
      exact_mod_cast (add_left_inj 2).mp h.symm
  simp only [Localization.physicalVelocity_explicitLocalization] at key
  exact key

/-- **"They just miss the Prodi–Serrin condition"** (Theorem 1, last sentence, the half "they
miss (1.3)"), for the fields of the existing route. Let `D` be an unstable profile of PDEAtlas,
`R > 0` a radius of its cutoff, `s` a parameter and `T > 0`. Then `physicalVelocity D R s` does
not satisfy (1.3) on `[0, T)`. For all finite `q > 3`, `r > 2` with `3/q + 2/r ≤ 1` its norm in
`L^r((0, T'); L^q(ℝ³))` is infinite for some `T' < T`. It is the case of
`not_isProdiSerrin_of_tendsto`: the ancient correction tends to zero in `H³` as `τ → -∞`.

The infinite value is a divergent integral: the slices at positive times are in `L^q`, and
their norms are measurable in `t` (`memLp_velocitySlice_physicalVelocity`,
`aestronglyMeasurable_eLpNorm_velocitySlice`). No uniqueness theorem is used. The fields are
the solutions of the existing route when `R` is at or above the threshold and `s ∈ [0, 1]`. -/
theorem not_isProdiSerrin_physicalVelocity (D : Nonuniqueness.UnstableProfile) {R : ℝ}
    (hR : 0 < R) (s : ℝ) {T : ℝ} (hT : 0 < T) :
    ¬IsProdiSerrin T fun t x ↦ physicalVelocity D R s (PDE.Common.timeSpaceCons t x) := by
  have key := not_isProdiSerrin_of_tendsto (D.explicitLocalization R hR)
    (tendsto_norm_ancientLift_atBot D.dichotomy.η_pos (ancientCorrection D R s)) hT
  simp only [Localization.physicalVelocity_explicitLocalization] at key
  exact key

/-- **Theorem 1 of Hou, Wang and Yang with its last sentence** (arXiv:2509.25116v3, p. 1), in
level 8's reading and with no hypothesis. There are a datum `u₀` and a sequence `u 0, u 1, …`
with every clause of level 8's `LerayHopfFamily`, such that no `u n` satisfies the condition (1.3)
of Prodi and Serrin on any interval `[0, T)`, `T > 0`. The clauses of `LerayHopfFamily` are listed
at `lerayHopfFamily_physicalVelocity`. The condition (1.3) is level 8's `IsProdiSerrin`, with finite
exponents `q > 3`, `s > 2`, `3/q + 2/s ≤ 1`.

Level 8's `exists_lerayHopfFamily` is the first part. Level 8 proves the second part for `T = 1`
from the uniqueness theorem of Prodi and Serrin as a hypothesis
(`LerayHopfFamily.not_isProdiSerrin`), and `Exact.not_isProdiSerrin_of_lerayHopfFamily` removes the
hypothesis. Here the
datum and the sequence are those of `lerayHopfFamily_physicalVelocity` for level 8's profile
`unstableProfile` at its threshold radius. The second part is
`not_isProdiSerrin_physicalVelocity`: the mixed norm of (1.3) is bounded from below near
`t = 0` and is infinite. -/
theorem exists_lerayHopfFamily_not_isProdiSerrin :
    ∃ (u₀ : ℝ³ → ℝ³) (u : ℕ → ℝ → ℝ³ → ℝ³),
      LerayHopfFamily u₀ u ∧ ∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n) :=
  ⟨_, _, lerayHopfFamily_physicalVelocity Nonuniqueness.unstableProfile le_rfl, fun _ _ hT ↦
    not_isProdiSerrin_physicalVelocity Nonuniqueness.unstableProfile
      (lt_of_lt_of_le one_pos Nonuniqueness.unstableProfile.one_le_ancientThreshold) _ hT⟩

end NavierStokes.Nonuniqueness.Exact
