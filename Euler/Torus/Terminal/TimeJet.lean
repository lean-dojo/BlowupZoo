/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTimeJet.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.TruncatedParentProjectedMomentum
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The time derivative at a fixed point of space on a closed time interval

The fields of a stage live on a closed time interval `[a,b]`, so their time derivatives at a fixed
point are taken within it, one-sided at the end points. `TorusEuler.slabTimeJet` is this derivative:
`slabTimeJet a b q f t x` is the derivative of order `q` of `r ↦ f r x` within `[a,b]` at `t`. For
`f` smooth on `[a,b] × ℝ³` it is smooth again by `TorusEuler.slabTimeJet_smooth`, and by
`TorusEuler.slabTimeJet_eq_of_subset` a shorter interval gives the same derivative. About thirty
modules state their bounds with it, such as `Euler.Torus.Terminal.CoefficientTimeBase`.

## Motivation

The two lemmas of the auxiliary note on terminal smoothness (Lemmas 1.2 and 1.3) bound time
derivatives of the fields of stage `j` on the closed interval `[0, S_j]`, and the note says that
they are taken at a fixed spatial point. The end point `S_j` lies beyond the blowup time, and
the fields are defined on the closed interval only. Which derivative is meant at the end points,
and does it have the properties that the estimates use: is it smooth, is it periodic, and does
it stay the same when the interval is shortened to the slab of a later stage? This module
defines the derivative and proves these properties. The module serves the auxiliary theorem on
terminal smoothness, not Theorem 1.1.

## The idea

For a field `f(t, x)` fix the point `x` and differentiate `t ↦ f(t, x)` repeatedly within the
closed interval `[a, b]`. In the interior this is the ordinary derivative, and at an end point
it is the one-sided derivative. If `f` is smooth on `[a, b] × ℝ³`, with derivatives taken within
this closed set, then one time derivative of `f` is again smooth there, and by induction so is
every time derivative. Each of them therefore has smooth time slices and is differentiable in
time with the next one as its derivative. A difference quotient of periodic functions is
periodic, so periodicity in space passes to the time derivatives. Finally, on a closed interval
that is not a point a derivative within the interval is unique. So a function that is
differentiable within `[a, b]` has the same derivative within a shorter interval `[c, d]`, at
the end points of `[c, d]` too, and by induction the time derivatives of every order agree.

## Main results

* **definition** `TorusEuler.slabTimeJet`: `slabTimeJet a b q f t x` is the derivative of order
  `q` of `r ↦ f r x` within `[a, b]` at `t`.
* **lemma** `TorusEuler.slabTimeJet_smooth`: if `a < b` and `f` is smooth on `[a, b] × ℝ³`, then
  so is every time derivative `slabTimeJet a b q f`.
* **lemma** `TorusEuler.hasDerivWithinAt_slabTimeJet`: under the same hypotheses, at every time
  of `[a, b]` and every point, the time derivative of order `q` is differentiable in time within
  `[a, b]`, with the time derivative of order `q + 1` as its derivative.
* **lemma** `TorusEuler.slabTimeJet_periodic`: if `f` is periodic in space at every time of
  `[a, b]`, then so is each of its time derivatives.
* **lemma** `TorusEuler.slabTimeJet_eq_of_subset`: if `c < d`, `[c, d] ⊆ [a, b]`, `a < b` and `f` is
  smooth on `[a, b] × ℝ³`, then at every time of `[c, d]` and every point the time derivatives of
  `f` within `[c, d]` and within `[a, b]` are equal.

## Relations

That one time derivative of a smooth field is smooth on the closed slab is
`TorusEuler.contDiffOn_sliceTimeDerivWithin_Icc`
(`Euler.Torus.Fourier.TruncatedParentProjectedMomentum`), which the main theorem uses for the
first time derivative of a truncated field. `slabTimeJet` is the derivative in the statements of
the two lemmas of the note, `TorusEuler.InductiveEulerStages.StageTimeBounds` and
`TorusEuler.InductiveEulerStages.StageMixedIncrementBound`
(`Euler.Torus.Terminal.StageTimeBounds`), and about thirty modules of the folder `Terminal` use
it. `slabTimeJet_eq_of_subset` is used by
`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentMixedJetBounds`, which restricts the
bounds of a parent from its own slab to the shorter slab of its child.

## What stays open

Nothing is estimated here. The smoothness of the field on the closed slab is a hypothesis of
most statements. The stages of the construction and their residuals have it.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Eulerian time jet evaluates the within-time derivative at a fixed spatial point.

For a field `f` that depends on a time and a point of `ℝ³`, `slabTimeJet a b q f t x` is the
derivative of order `q` of the function `r ↦ f r x` within the closed interval `[a, b]`, at the
time `t`. So the point `x` is fixed, and at the end points of the interval the derivative is
one-sided. This is the time derivative of the two lemmas of the auxiliary note, and the bounds
of the folder for Eulerian fields are stated with it. -/
noncomputable abbrev slabTimeJet (a b : ℝ) (q : ℕ) (f : ℝ → Vec3 → E) (t : ℝ) (x : Vec3) :=
  iteratedDerivWithin q (fun r => f r x) (Icc a b) t

/-- The time derivative of order zero of a field is the field. -/
@[simp] theorem slabTimeJet_zero (a b : ℝ) (f : ℝ → Vec3 → E) :
    slabTimeJet a b 0 f = f := by
  funext t x
  change iteratedDerivWithin 0 (fun r => f r x) (Icc a b) t = f t x
  simp only [iteratedDerivWithin_zero]

/-- The time derivative of order `q + 1` at a fixed point is the derivative within `[a, b]` of
the time derivative of order `q` at that point. -/
theorem slabTimeJet_succ (a b : ℝ) (q : ℕ) (f : ℝ → Vec3 → E) (t : ℝ) (x : Vec3) :
    slabTimeJet a b (q + 1) f t x =
      derivWithin (fun r => slabTimeJet a b q f r x) (Icc a b) t := by
  rw [slabTimeJet, iteratedDerivWithin_succ]

/-- The time derivative of order `q + 1` of a field is the time derivative of order `q` of its
first time derivative within `[a, b]`. -/
theorem slabTimeJet_succ' (a b : ℝ) (q : ℕ) (f : ℝ → Vec3 → E) :
    slabTimeJet a b (q + 1) f =
      slabTimeJet a b q (fun t x => derivWithin (fun r => f r x) (Icc a b) t) := by
  funext t x
  exact congrFun (iteratedDerivWithin_succ' (n := q) (f := fun r => f r x) (s := Icc a b)) t

/-- If `a < b` and the field `f` is smooth on the closed slab `[a, b] × ℝ³`, with derivatives
taken within the slab, then its time derivative of every order `q`, taken at a fixed point
within `[a, b]`, is smooth on the slab too.

All later statements about time derivatives of the fields of a stage rest on this. The proof is
an induction on `q`; the step is that one time derivative of a field that is smooth on the
closed slab is smooth there. -/
theorem slabTimeJet_smooth {a b : ℝ} {f : ℝ → Vec3 → E} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3))) (q : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (slabTimeJet a b q f)) (Icc a b ×ˢ (univ : Set Vec3)) := by
  induction q with
  | zero => simpa only [slabTimeJet_zero] using hf
  | succ q ih =>
    have h : slabTimeJet a b (q + 1) f =
      (fun t x => derivWithin (fun r => slabTimeJet a b q f r x) (Icc a b) t) :=
      funext fun t => funext fun x => slabTimeJet_succ a b q f t x
    rw [h]
    exact contDiffOn_sliceTimeDerivWithin_Icc hab ih

/-- If `a < b` and `f` is smooth on `[a, b] × ℝ³`, then at every time `t` of `[a, b]` the time
derivative of order `q` of `f` is a smooth function of the point of space. -/
theorem slabTimeJet_slice_smooth {a b : ℝ} {f : ℝ → Vec3 → E} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3)))
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (slabTimeJet a b q f t) := by
  have h := slabTimeJet_smooth hab hf q
  exact contDiffOn_univ.mp
    (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩))

/-- If `a < b` and `f` is smooth on `[a, b] × ℝ³`, then at every time `t` of `[a, b]` and every
point `x` the function `r ↦ slabTimeJet a b q f r x` is differentiable within `[a, b]` at `t`, and
its derivative is `slabTimeJet a b (q + 1) f t x`. So the time derivatives of consecutive orders
are derivatives of each other, at the end points of the interval too. The proof uses that the
time derivative of order `q` is smooth on the closed slab. -/
theorem hasDerivWithinAt_slabTimeJet {a b : ℝ} {f : ℝ → Vec3 → E} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3)))
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc a b) (x : Vec3) :
    HasDerivWithinAt (fun r => slabTimeJet a b q f r x)
      (slabTimeJet a b (q + 1) f t x) (Icc a b) t := by
  rw [slabTimeJet_succ]
  have h := (slabTimeJet_smooth hab hf q).comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun r hr => ⟨hr, mem_univ x⟩)
  exact (h.differentiableOn (by simp) t ht).hasDerivWithinAt

/-- If the field `f` is periodic in space, with respect to the integer lattice, at every time of
`[a, b]`, then its time derivative of every order `q` is periodic in space at every time of
`[a, b]`. No smoothness is assumed. The proof is an induction on `q`: the functions of time at
two points that differ by a lattice vector agree on `[a, b]`, so their derivatives within
`[a, b]` agree. -/
theorem slabTimeJet_periodic {a b : ℝ} {f : ℝ → Vec3 → E}
    (hf : ∀ t ∈ Icc a b, SpatiallyPeriodic (f t)) (q : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    SpatiallyPeriodic (slabTimeJet a b q f t) := by
  induction q generalizing t with
  | zero => simpa only [slabTimeJet_zero] using hf t ht
  | succ q ih =>
    intro k x
    simp_rw [slabTimeJet_succ]
    exact derivWithin_congr (fun r hr => ih hr k x) (ih ht k x)

/-- A time jet on a smaller nondegenerate slab agrees with the parent jet, including its endpoints.

Let `c < d`, `[c, d] ⊆ [a, b]` and `a < b`, and let `f` be smooth on `[a, b] × ℝ³`. Then for every
order `q`, every time `t` of `[c, d]` and every point `x`, the time derivative of order `q` of `f`
taken within `[c, d]` equals the one taken within `[a, b]`.

The slab of a stage is shorter than the slab of its parent, and this lemma moves the time
bounds of the parent to the slab of its child. The proof is an induction on `q`: the time
derivative within `[a, b]` restricts to a derivative within `[c, d]`, and a derivative within a
closed interval that is not a point is unique. -/
theorem slabTimeJet_eq_of_subset {a b c d : ℝ} {f : ℝ → Vec3 → E}
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    (hab : a < b) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3)))
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc c d) (x : Vec3) :
    slabTimeJet c d q f t x = slabTimeJet a b q f t x := by
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
    rw [slabTimeJet_succ c d]
    refine (derivWithin_congr (fun r hr => ih hr) (ih ht)).trans ?_
    exact ((hasDerivWithinAt_slabTimeJet hab hf q (hsub ht) x).mono hsub).derivWithin
      (uniqueDiffOn_Icc hcd t ht)

end TorusEuler
