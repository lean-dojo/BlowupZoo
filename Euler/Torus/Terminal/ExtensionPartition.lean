/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalExtensionPartition.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Patching local smooth extensions with a partition of unity

If near every point of an open set `D` there is a smooth function that equals `f` on the part of a
set `A` in its domain, a weighted sum over a smooth partition of unity is smooth on `D` and still
equals `f` on `A ∩ D`. This is `TorusEuler.exists_contDiffOn_extension_of_local`, for `D` open in a
real normed space of finite dimension and any set `A`. `Euler.Torus.Terminal.SeeleyExtension` uses
it to patch the local extensions of the solution through the final time.

## Motivation

The extension of the solution through the final time is first built near each point: before
the final slice it is the solution, across the slice it is the solution glued to a Borel
extension, and each of these lives on its own open set. How does one obtain a single smooth
field from them? Section 3 of the auxiliary note patches the local extensions with a partition
of unity, and this module is that step, in the form needed for the auxiliary theorem on
terminal smoothness.

## The idea

Let `f` be given on a set `A`, and suppose that near every point of an open set `D` there is a
smooth function that equals `f` on the part of `A` in its domain. The condition "equal to `f` at
a point of `A`" is preserved by every average with weights that sum to one. Take a smooth
partition of unity subordinate to the domains of the local functions and form the weighted sum.
It is smooth on `D`, since near each point only finitely many terms are present, and it still
equals `f` on `A ∩ D`.

## Main results

* **lemma** `TorusEuler.exists_contDiffOn_extension_of_local`: let `E` be a real normed space of
  finite dimension, `D ⊆ E` open, `A ⊆ E` any set and `f : E → F`. If every `x ∈ D` has an open
  neighborhood `W` and a function `g` that is smooth on `W` and equals `f` on `A ∩ W`, then there
  is one function that is smooth on `D` and equals `f` on `A ∩ D`.

## Relations

The proof applies Mathlib's theorem on smooth sections with values in convex sets
(`exists_contMDiffMap_forall_mem_convex_of_local`), with the convex set `{f x}` at the points of
`A` and the whole space elsewhere. `Euler.Torus.Terminal.SeeleyExtension` uses the lemma twice:
to patch the three kinds of local extensions near a time slice, and to patch the extension to
later times with the extension to earlier times
(`TorusEuler.exists_smoothExtensionOfClosedTimeSlab`).

## What stays open

The local extensions are hypotheses. They come from `TorusEuler.exists_terminalBorelExtension`
and `TorusEuler.contDiffOn_terminalPiecewise_of_timeJets`. The lemma gives no bound for the
patched function and does not single one out.
-/

@[expose] public section

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TorusEuler

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth local extension near every point of an open set gives a single smooth
extension there. The restrictions on the agreement set are affine, so a smooth
partition of unity preserves them. Precisely: let `E` have finite dimension, let `D` be open and
let `A` be any set. If every `x ∈ D` has an open neighborhood `W` and a function `g` that is
smooth on `W` and equals `f` on `A ∩ W`, then some function is smooth on `D` and equals `f` on
`A ∩ D`. The extension of a field through a time slice is built locally and patched with this
lemma (`Euler.Torus.Terminal.SeeleyExtension`). The proof asks for a smooth map on `D` whose
value at `x` lies in the convex set `{f x}` when `x ∈ A` and is free otherwise. The local
functions are local solutions, and Mathlib's partition of unity argument gives a global one. -/
theorem exists_contDiffOn_extension_of_local {D A : Set E} {f : E → F}
    (hD : IsOpen D)
    (hlocal : ∀ x ∈ D, ∃ (W : Set E) (g : E → F), IsOpen W ∧ x ∈ W ∧
      ContDiffOn ℝ ∞ g W ∧ EqOn g f (A ∩ W)) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g D ∧ EqOn g f (A ∩ D) := by
  classical
  let U : Opens E := ⟨D, hD⟩
  let : LocallyCompactSpace U := hD.isOpenEmbedding_subtypeVal.locallyCompactSpace
  -- the convex constraint at each point: the value `f x` on `A`, no constraint elsewhere
  let target (x : U) : Set F := if (x : E) ∈ A then {f x} else univ
  have htarget : ∀ x, Convex ℝ (target x) := by
    intro x
    by_cases hx : (x : E) ∈ A
    · simp [target, hx, convex_singleton]
    · simp [target, hx, convex_univ]
  -- a smooth map on `D` that satisfies the constraint, from the local extensions
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
      (I := 𝓘(ℝ, E)) (n := ⊤) htarget (by
    intro x
    rcases hlocal x x.property with ⟨W, g, hW, hxW, hg, heq⟩
    refine ⟨Subtype.val ⁻¹' W, ?_, fun y => g y, ?_, ?_⟩
    · exact (hW.preimage continuous_subtypeVal).mem_nhds hxW
    · intro y hy
      apply ContMDiffAt.contMDiffWithinAt
      apply contMDiffAt_subtype_iff.mpr
      exact (hg y hy).contDiffAt (hW.mem_nhds hy) |>.contMDiffAt
    · intro y hy
      by_cases hyA : (y : E) ∈ A
      · simpa [target, hyA] using heq ⟨hyA, hy⟩
      · simp [target, hyA])
  -- extend it by zero outside `D` and read off smoothness and the values on `A`
  let G : E → F := Subtype.val.extend g 0
  have hG (x : U) : G x = g x := Subtype.val_injective.extend_apply _ _ _
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    let x' : U := ⟨x, hx⟩
    apply ContDiffAt.contDiffWithinAt
    apply ContMDiffAt.contDiffAt
    apply (contMDiffAt_subtype_iff (x := x')).mp
    have hEq : (fun z : U => G z) = (fun z : U => g z) := funext hG
    rw [hEq]
    exact g.contMDiff.contMDiffAt
  · intro x hx
    let x' : U := ⟨x, hx.2⟩
    change G (x' : E) = f (x' : E)
    rw [hG x']
    simpa [target, hx.1, x'] using hg x'

end TorusEuler
