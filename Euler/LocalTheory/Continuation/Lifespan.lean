/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Evolution.Restriction

public import Euler.LocalTheory.Continuation.Endpoint

/-!
# The maximal lifespan of an Euler datum

The time `T*(u₀)` of Theorem 1.1 is the supremum of the horizons `T` on which the datum has a
smooth Euler evolution on `[0, T]`. Local existence (§5.1, a theorem of Kato) makes this set
nonempty, so `T*(u₀) > 0`. Existence below the supremum and failure above it follow from
restriction. The partial evolutions of a finite lifespan agree with each other by uniqueness.
Whether the endpoint itself is attained is left to the continuation theorems of §6.3, which
exclude it (`EulerOrdinarySobolev.FiniteLifespan.no_endpoint`).

## Main definitions

* `EulerOrdinarySobolev.HasEulerEvolution`: the datum has an evolution on `[0, T]`.
* `EulerOrdinarySobolev.FiniteLifespan`: a finite lifespan `T*(u₀)` of the datum.
* `EulerOrdinarySobolev.FiniteLifespan.evolution`: the evolution on `[0, S]` for `S < T*`.

## Main results

* `EulerOrdinarySobolev.exists_finite_lifespan`: local existence and failure at a horizon `B`
  give a finite lifespan `T* ≤ B`.
* `EulerOrdinarySobolev.FiniteLifespan.endpoint_of_bounded_gradient`: bounded gradient
  integrals give an evolution on the closed interval `[0, T*]`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.3; Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 20.
* T. Kato, *Nonstationary flows of viscous and ideal fluids in R³*, J. Funct. Anal. 9 (1972), no. 3,
  296–305, [doi:10.1016/0022-1236(72)90003-1](https://doi.org/10.1016/0022-1236(72)90003-1).
  Local existence of smooth solutions, `T*(u₀) > 0`, as cited in Section 1 of OpenAI's paper.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set EulerLpTranslation EulerLpTranslation.SmoothL2Field

/-- The datum `A` has a smooth Euler evolution on `[0, T]` with `T > 0`. -/
@[expose] def HasEulerEvolution (A : SmoothL2Field ℝ^3) (T : ℝ) : Prop :=
  ∃ hT : 0 < T, ∃ U : Evolution T hT.le, U.velocity ⟨0, le_rfl, hT.le⟩ = A

/-- Existence on `[0, T]` gives existence on every shorter interval. -/
private theorem HasEulerEvolution.restrict {A : SmoothL2Field ℝ^3} {T : ℝ}
    (h : HasEulerEvolution A T) (S : ℝ) (hS : 0 < S) (hST : S ≤ T) :
    HasEulerEvolution A S := by
  obtain ⟨hT, U, hU⟩ := h
  exact ⟨hS, U.restrictTime S hS.le hST, hU⟩

/-- If existence fails at `B`, every horizon with existence is below `B`. -/
private theorem HasEulerEvolution.lt_of_failure {A : SmoothL2Field ℝ^3} {T B : ℝ}
    (h : HasEulerEvolution A T) (hB : 0 < B) (hfail : ¬ HasEulerEvolution A B) : T < B := by
  by_contra hn
  exact hfail (h.restrict B hB (le_of_not_gt hn))

/-- A finite maximal lifespan `T*(u₀)` of the datum `A`, the time of Theorem 1.1: a time
`T* = duration > 0` such that `A` has a smooth Euler evolution on `[0, S]` for every `0 < S < T*`
and on no `[0, S]` with `S > T*`. These conditions make `T*` the supremum of the existence times.
Positivity is the local existence `T*(u₀) > 0` stated before Theorem 1.1, which the paper cites
from Kato. The partial evolutions are `EulerOrdinarySobolev.FiniteLifespan.evolution`, and
`EulerOrdinarySobolev.FiniteLifespan.no_endpoint` excludes an evolution on `[0, T*]` itself. -/
structure FiniteLifespan (A : SmoothL2Field ℝ^3) where
  /-- The lifespan `T*`. -/
  duration : ℝ
  /-- The lifespan is positive. -/
  duration_pos : 0 < duration
  /-- A smooth solution exists on every interval `[0,S]` with `S < T*`. -/
  shorter : ∀ S, 0 < S → S < duration → HasEulerEvolution A S
  /-- No smooth solution exists on an interval `[0,S]` with `S > T*`. -/
  maximal : ∀ S, duration < S → ¬ HasEulerEvolution A S

/-- A datum with an evolution on some `[0, T]` and none on `[0, B]` has a finite lifespan
`T* ≤ B`, the supremum of its existence times. For the limiting datum `u₀` of (6.3), local
existence (§5.1) gives the first hypothesis, and the non-persistence argument of §6.2 gives the
second with `B = S_base`. The conclusion is the outer bound `0 < T*(u₀) ≤ S_base` of (6.6). -/
theorem exists_finite_lifespan (A : SmoothL2Field ℝ^3) (B : ℝ) (hB : 0 < B)
    (hlocal : ∃ T, HasEulerEvolution A T) (hfail : ¬ HasEulerEvolution A B) :
    ∃ L : FiniteLifespan A, L.duration ≤ B := by
  let times : Set ℝ := {T | HasEulerEvolution A T}
  have hne : times.Nonempty := hlocal
  have hbound : ∀ T ∈ times, T ≤ B := fun T hT ↦ (hT.lt_of_failure hB hfail).le
  have hbdd : BddAbove times := ⟨B, hbound⟩
  have hpos : 0 < sSup times := by
    obtain ⟨T, hT⟩ := hlocal
    exact hT.choose.trans_le (le_csSup hbdd hT)
  refine ⟨{
    duration := sSup times
    duration_pos := hpos
    shorter := ?_
    maximal := ?_ }, csSup_le hne hbound⟩
  · intro S hS hST
    obtain ⟨T, hT, hST'⟩ := exists_lt_of_lt_csSup hne hST
    exact hT.restrict S hS hST'.le
  · intro S hST hS
    exact (not_le_of_gt hST) (le_csSup hbdd hS)

namespace FiniteLifespan

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)

/-- The evolution on `[0, S]` for a horizon `S` below the lifespan. -/
@[expose] def evolution (S : ℝ) (hS : 0 < S) (hST : S < L.duration) : Evolution S hS.le :=
  (L.shorter S hS hST).choose_spec.choose

/-- The partial evolutions start from the datum. -/
theorem evolution_initial (S : ℝ) (hS : 0 < S) (hST : S < L.duration) :
    (L.evolution S hS hST).velocity ⟨0, le_rfl, hS.le⟩ = A :=
  (L.shorter S hS hST).choose_spec.choose_spec

/-- Two partial evolutions agree on the shorter interval. -/
theorem evolution_agrees (S T : ℝ) (hS : 0 < S) (hT : 0 < T)
    (hSL : S < L.duration) (hTL : T < L.duration) (hST : S ≤ T)
    (t : Icc (0 : ℝ) S) :
    (L.evolution T hT hTL).velocity ⟨t, t.property.1, t.property.2.trans hST⟩ =
        (L.evolution S hS hSL).velocity t ∧
      (L.evolution T hT hTL).pressureForce ⟨t, t.property.1, t.property.2.trans hST⟩ =
        (L.evolution S hS hSL).pressureForce t :=
  endpoint_matches_partial (L.evolution T hT hTL) A (L.evolution_initial T hT hTL)
    S hS hST (L.evolution S hS hSL) (L.evolution_initial S hS hSL) t

/-- If the gradient integrals of all partial evolutions are bounded, the datum has an evolution
on its full lifespan. -/
theorem endpoint_of_bounded_gradient (G : ℝ)
    (hG : ∀ S (hS : 0 < S) (hST : S < L.duration) t,
      (L.evolution S hS hST).gradientIntegral t ≤ G) : HasEulerEvolution A L.duration := by
  refine ⟨L.duration_pos, ?_⟩
  apply exists_smooth_endpoint L.duration L.duration_pos A G
  intro S hS hST
  exact ⟨L.evolution S hS hST, L.evolution_initial S hS hST, hG S hS hST⟩

end FiniteLifespan
end EulerOrdinarySobolev
