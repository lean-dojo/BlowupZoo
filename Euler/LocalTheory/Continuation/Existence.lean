/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Continuation.Basic
import Euler.LocalTheory.Evolution.ClassicalClass

/-!
# Existence exactly below the maximal lifespan

A finite maximal lifespan `T*` of an initial velocity `A` describes every smooth solution from
`A`: a smooth Euler evolution on `[0, T]` exists exactly when `0 < T < T*`. Existence below
`T*` is the field `FiniteLifespan.shorter`. At `T = T*` existence fails by
`FiniteLifespan.no_endpoint`, the continuation argument of §6.3, and beyond `T*` it fails by
maximality.
`HasScalarEulerEvolution` is the same solution notion with a scalar pressure in place of the
pressure-force path. Theorem 1.1 in `Euler.Outline` and the Comparator transfer in
`Euler.Comparator.Bridge.Sobolev` use it in this form.

## Main definitions

* `EulerOrdinarySobolev.HasScalarEulerEvolution`: a smooth Euler solution on `[0, T]` with a
  scalar pressure.

## Main results

* `EulerOrdinarySobolev.hasScalarEulerEvolution_iff`: the scalar-pressure notion agrees with
  `HasEulerEvolution`.
* `EulerOrdinarySobolev.FiniteLifespan.hasEulerEvolution_iff`: a smooth evolution on `[0, T]`
  exists exactly when `0 < T < T*`.
* `EulerOrdinarySobolev.FiniteLifespan.hasScalarEulerEvolution_iff`: the same for the
  scalar-pressure notion.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3 and Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set EulerLpTranslation EulerLpTranslation.SmoothL2Field

/-- A smooth Euler solution on `[0, T]` with initial velocity `A` and a scalar pressure,
with all-order spatial Sobolev regularity and one strong time derivative. Only the
pressure itself is prescribed, not a separate pressure-force path. -/
def HasScalarEulerEvolution (A : SmoothL2Field ℝ^3) (T : ℝ) : Prop :=
  ∃ hT : 0 < T, ∃ u : Icc (0 : ℝ) T → SmoothL2Field ℝ^3,
    IsSmoothScalarEuler (hT := hT.le) u ∧ u ⟨0,le_rfl,hT.le⟩=A

/-- The scalar-pressure notion agrees with `HasEulerEvolution`, which carries the
pressure force as a separate path. -/
theorem hasScalarEulerEvolution_iff (A : SmoothL2Field ℝ^3) (T : ℝ) :
    HasScalarEulerEvolution A T ↔ HasEulerEvolution A T := by
  constructor
  · rintro ⟨hT,u,hu,hinit⟩
    obtain ⟨U,hU⟩ := (exists_evolution_iff_scalar hT u).mpr hu
    exact ⟨hT,U,by rw [hU]; exact hinit⟩
  · rintro ⟨hT,U,hinit⟩
    exact ⟨hT,U.velocity,(exists_evolution_iff_scalar hT U.velocity).mp ⟨U,rfl⟩,hinit⟩

namespace FiniteLifespan

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)

/-- A smooth evolution on `[0, T]` exists exactly when `0 < T < T*`. At `T = T*` it fails
by `no_endpoint`, and beyond `T*` by maximality. -/
private theorem hasEulerEvolution_iff (T : ℝ) :
    HasEulerEvolution A T ↔ 0 < T ∧ T < L.duration := by
  constructor
  · intro h
    refine ⟨h.choose,?_⟩
    by_contra hn
    rcases (le_of_not_gt hn).eq_or_lt with heq | hlt
    · rw [← heq] at h
      exact L.no_endpoint h
    · exact L.maximal T hlt h
  · rintro ⟨hT,hTL⟩
    exact L.shorter T hT hTL

/-- A scalar-pressure solution on `[0, T]` exists exactly when `0 < T < T*`. -/
theorem hasScalarEulerEvolution_iff (T : ℝ) :
    HasScalarEulerEvolution A T ↔ 0 < T ∧ T < L.duration :=
  (EulerOrdinarySobolev.hasScalarEulerEvolution_iff A T).trans (L.hasEulerEvolution_iff T)

end FiniteLifespan
end EulerOrdinarySobolev
