/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTimeCutoffCommutation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.PhysicalJetData
public import Euler.Torus.Induction.TruncatedChildStage
public import Euler.Torus.Terminal.TimeJet
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Fourier cutoff and the Leray projection commute with time derivatives

For a field `V` that is smooth on `[0, T] × ℝ³` and periodic, the time derivative at a fixed point
of space passes through the Fourier cutoff and through the Leray projection.
`TorusEuler.slabTimeJet_periodicLerayHolderLift`: at every time of `[0, T]` and every point, the
time derivative of order `j` of `ℙ V` is `ℙ` applied to that of `V`.
`TorusEuler.slabTimeJet_realVectorFourierCutoff` is the same for the cutoff with any symbol `ψ` and
frequency `Λ`, and `TorusEuler.TruncatedChildStage.slabTimeJet_velocity` is its form for a truncated
stage. `Euler.Torus.Terminal.TimeCutoffResidual`, `Euler.Torus.Terminal.TimeCutoffBounds`,
`Euler.Torus.Terminal.TimeVelocityCutoff` and `Euler.Torus.Terminal.ParentTime` use these
identities.

## Motivation

The estimates of the auxiliary note on terminal smoothness for the truncated field `S_Λ V` and for
its residual differentiate in time through two operators that act in space only: the Fourier
cutoff `S_Λ` and the Leray projection `ℙ`. The note uses `∂ₜ^q (S_Λ - Id) V = (S_Λ - Id) ∂ₜ^q V` in
its paragraph on the truncation difference in Section 2, and it differentiates the projected
momentum equation (7.5) of the paper under `ℙ`. Is this exchange justified for the time
derivative at a fixed point of space, taken within a closed time interval? This module proves
that it is, for every order. The module serves the auxiliary theorem on terminal smoothness, not
Theorem 1.1.

## The idea

A field that is smooth in time and space together and periodic has time derivatives at a fixed
point which are again smooth and periodic, so each of them is a continuous function on the
torus, to which the cutoff applies. The cutoff of a function on the torus is a finite
combination of Fourier coefficients, and a Fourier coefficient is an integral over the cell, so
one time derivative passes through it. An induction on the order gives the statement for the
time derivative of every order.

The Leray projection is not a finite combination of Fourier coefficients, so the argument is
different. The time derivatives of the field form curves in the space of `C^{0,1/2}` functions on
the torus, and each curve is differentiable in the norm of that space with the next one as its
derivative. The projection is a bounded linear operator on this space, and the value at a point
is a bounded linear functional. A bounded linear map commutes with the derivative of a curve,
and an induction on the order concludes.

## Main results

* **lemma** `TorusEuler.exists_continuousTorusTimeJets`: for a field `V` that is smooth on
  `[0, T] × ℝ³`, `T > 0`, and periodic at every time of `[0, T]`, there are continuous functions
  `g j t` on the torus that represent the time derivative of order `j` of `V` at every time `t`
  of `[0, T]`.
* **lemma** `TorusEuler.slabTimeJet_realVectorFourierCutoff`: for such `V` and `g`, every symbol
  `ψ` and every `Λ`, at every time of `[0, T]` and every point the time derivative of order `j`
  of the cutoff of `V` is the cutoff of `g j t`, that is, of the time derivative of order `j` of
  `V`.
* **family** `TorusEuler.TruncatedChildStage.slabTimeJet_velocity`: for every truncated stage
  over a smooth `V`, the time derivative of order `j` of its velocity is the cutoff of the time
  derivative of order `j` of `V`.
* **lemma** `TorusEuler.slabTimeJet_periodicLerayHolderLift`: for `V` smooth on `[0, T] × ℝ³` and
  periodic, at every time of `[0, T]` and every point the time derivative of order `j` of `ℙ V`
  is `ℙ` applied to the time derivative of order `j` of `V`.

## Relations

One time derivative through the cutoff is
`TorusEuler.hasDerivWithinAt_realVectorFourierCutoff_time`
(`Euler.Torus.Fourier.TruncatedParentProjectedMomentum`), which the main theorem uses for the
first order. The curves in the space of `C^{0,1/2}` functions are
`TorusEuler.exists_halfHolder_timeCurves_of_periodic_jets`
(`Euler.Torus.Endpoint.PhysicalJetData`), and the projection is
`TorusEuler.periodicLerayHolderLift` with the bounded operator
`TorusEuler.endpointStrongSpatialLeray`. The time derivative at a fixed point is
`TorusEuler.slabTimeJet` (`Euler.Torus.Terminal.TimeJet`).

The cutoff lemmas are used in `Euler.Torus.Terminal.TimeVelocityCutoff`,
`Euler.Torus.Terminal.TimeCutoffResidual` and `Euler.Torus.Terminal.TimeCutoffBounds`. The lemma
for the Leray projection is used in `Euler.Torus.Terminal.TimeCutoffResidual` and in
`Euler.Torus.Terminal.ParentTime`, where the momentum equation of a stage is differentiated in
time.

## What stays open

Nothing is estimated here: the module contains identities only. The smoothness of the field on
the closed slab and its periodicity are hypotheses, and the fields of the construction have
both.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)
local notation "Slab(" T ")" => Set.prod (Icc (0 : ℝ) T) (univ : Set Vec3)

/-- Every time jet of a jointly smooth periodic field has a continuous torus representative.

Let `V` be a field with values in a normed space that is smooth on `[0, T] × ℝ³`, `T > 0`, and
periodic at every time of `[0, T]`. Then there are continuous functions `g j t` on the torus, for
every order `j` and every real `t`, such that for `t` in `[0, T]` the value of `g j t` at the
image of `x` in the torus is the time derivative of order `j` of `V` at `(t, x)`, taken at the
fixed point `x` within `[0, T]`.

The Fourier cutoff and the Leray projection are defined on functions on the torus, and
this lemma makes them applicable to the time derivatives of a field. The proof uses that each
time derivative is smooth and periodic in space; outside `[0, T]` the function `g j t` is zero. -/
theorem exists_continuousTorusTimeJets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {V : ℝ → Vec3 → E}
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Slab(T)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (V t)) :
    ∃ g : ℕ → ℝ → C(Labels, E), ∀ j t, t ∈ Icc 0 T → ∀ x,
      g j t (toUnitTorus x) = slabTimeJet 0 T j V t x := by
  classical
  have h (j : ℕ) (t : ℝ) : ∃ g : C(Labels, E), t ∈ Icc 0 T →
      ∀ x, g (toUnitTorus x) = slabTimeJet 0 T j V t x := by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨g, hg⟩ := (slabTimeJet_periodic hper j ht).exists_continuousTorusFunction
        (slabTimeJet_slice_smooth hT hV j ht).continuous
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun ht' => (ht ht').elim⟩
  choose g hg using h
  exact ⟨g, hg⟩

/-- At all time orders the cutoff commutes with the actual within-slab Eulerian jet.

Let `V` be smooth on `[0, T] × ℝ³`, `T > 0`, and let `g j t` be continuous functions on the torus
that represent the time derivatives of `V` on `[0, T]`. Then for every symbol `ψ`, every `Λ`,
every order `j`, every time `t` of `[0, T]` and every point `x`, the time derivative of order `j`
of the Fourier cutoff of `V`, taken at the fixed point `x` within `[0, T]`, is the Fourier cutoff
of `g j t` at `x`: the cutoff of the time derivative of order `j` of `V`.

This is the identity `∂ₜ^q S_Λ V = S_Λ ∂ₜ^q V` that the auxiliary note uses for the truncation
difference and for the residual. The proof is an induction on `j`, with the statement for one
time derivative as the step. -/
theorem slabTimeJet_realVectorFourierCutoff {T Λ : ℝ} (hT : 0 < T) {V : Velocity}
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Slab(T)))
    (g : ℕ → ℝ → C(Labels, Vec3))
    (hg : ∀ j t, t ∈ Icc 0 T → ∀ x, g j t (toUnitTorus x) = slabTimeJet 0 T j V t x)
    (ψ : Vec3 → ℝ) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) :
    slabTimeJet 0 T j (fun r y => realVectorFourierCutoff ψ Λ (g 0 r) (toUnitTorus y)) t x =
      realVectorFourierCutoff ψ Λ (g j t) (toUnitTorus x) := by
  induction j generalizing t with
  | zero => rw [slabTimeJet_zero]
  | succ j ih =>
    rw [slabTimeJet_succ]
    have hd := hasDerivWithinAt_realVectorFourierCutoff_time hT (slabTimeJet_smooth hT hV j)
      (g j) (g (j + 1)) (hg j) (fun r hr y => by rw [hg (j + 1) r hr, slabTimeJet_succ]) ψ Λ ht x
    exact (hd.congr_of_mem (fun r hr => ih hr) ht).derivWithin (uniqueDiffOn_Icc hT t ht)

/-- The actual cutoff child uses the Fourier cutoff of each Eulerian time jet.

Let `s` be a `TruncatedChildStage` on `[0, T]`, `T > 0`, over a field `V` that is smooth on
`[0, T] × ℝ³`, and let `g j t` represent the time derivatives of `V` on the torus. Then at every
time `t` of `[0, T]` and every point `x`, the time derivative of order `j` of the velocity of `s`
is the Fourier cutoff, with the symbol and the frequency of `s`, of `g j t` at `x`.

The bounds for the time derivatives of a truncated velocity and of the truncation difference
start from this identity. The proof replaces the velocity of `s` by the cutoff of `V`, which it
is by definition, and applies `slabTimeJet_realVectorFourierCutoff`. -/
theorem TruncatedChildStage.slabTimeJet_velocity {T Λ : ℝ} {ψ : Vec3 → ℝ} {V RV : Velocity}
    (s : TruncatedChildStage T Λ ψ V RV) (hT : 0 < T)
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Slab(T)))
    (g : ℕ → ℝ → C(Labels, Vec3))
    (hg : ∀ j t, t ∈ Icc 0 T → ∀ x, g j t (toUnitTorus x) = slabTimeJet 0 T j V t x)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) :
    slabTimeJet 0 T j s.velocity t x = realVectorFourierCutoff ψ Λ (g j t) (toUnitTorus x) := by
  refine (iteratedDerivWithin_congr (g := fun r => realVectorFourierCutoff ψ Λ (g 0 r) (toUnitTorus x))
    ?_ ht).trans (slabTimeJet_realVectorFourierCutoff hT hV g hg ψ j ht x)
  intro r hr
  have hrep : s.approximateTorus r = g 0 r := by
    ext z
    obtain ⟨y, rfl⟩ := toUnitTorus_surjective z
    rw [s.approximate_rep r hr y, hg 0 r hr y, slabTimeJet_zero]
  change s.velocity r x = realVectorFourierCutoff ψ Λ (g 0 r) (toUnitTorus x)
  rw [s.velocity_eq_cutoff r, hrep]

/-- Time differentiation commutes with the actual Leray operator, via the
smooth time curves in the torus half-Hölder space.

Let `V` be a vector field that is smooth on `[0, T] × ℝ³`, `T > 0`, and periodic at every time of
`[0, T]`. Then for every order `j`, every time `t` of `[0, T]` and every point `x`, the time
derivative of order `j` of `t ↦ ℙ(V t)`, taken at the fixed point `x` within `[0, T]`, equals `ℙ`
applied to the time derivative of order `j` of `V` at the time `t`, at the point `x`. Here `ℙ` is
the periodic Leray projection `periodicLerayHolderLift`.

The projected momentum equation of a stage and the formula for the residual of a truncated
field are differentiated in time with this identity. The proof realizes the time derivatives of
`V` as curves in the space of `C^{0,1/2}` functions on the torus, each differentiable with the
next as its derivative, and uses that the projection followed by the evaluation at a point is a
bounded linear map on that space. -/
theorem slabTimeJet_periodicLerayHolderLift {T : ℝ} (hT : 0 < T) {V : Velocity}
    (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (Slab(T)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (V t))
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) :
    slabTimeJet 0 T j (fun r => periodicLerayHolderLift (V r)) t x =
      periodicLerayHolderLift (slabTimeJet 0 T j V t) x := by
  obtain ⟨U, hU, hEval, _⟩ := exists_halfHolder_timeCurves_of_periodic_jets hT
    (fun j => slabTimeJet 0 T j V) (slabTimeJet_smooth hT hV) (slabTimeJet_periodic hper)
    (fun j _ ht x => hasDerivWithinAt_slabTimeJet hT hV j ht x)
  let L := (HalfHolder.eval (E := Vec3) (toUnitTorus x)).comp endpointStrongSpatialLeray
  have hP (j : ℕ) (r : ℝ) (hr : r ∈ Icc 0 T) :
      periodicLerayHolderLift (slabTimeJet 0 T j V r) x = L (U j r) := by
    have hE := funext (hEval j r hr)
    rw [← hE, periodicLerayHolderLift_pullback]
    rfl
  have hD (j : ℕ) (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivWithinAt (U j)
      (U (j + 1) r) (Icc 0 T) r := by
    apply hasDerivWithinAt_halfHolder_of_eval_hasDerivWithinAt (hU j).continuousOn
      (hU (j + 1)).continuousOn _ hr
    intro z r' hr'
    obtain ⟨y, rfl⟩ := toUnitTorus_surjective z
    rw [hEval (j + 1) r' hr' y]
    exact (hasDerivWithinAt_slabTimeJet hT hV j hr' y).congr_of_mem (fun s hs => hEval j s hs y) hr'
  induction j generalizing t with
  | zero => rw [slabTimeJet_zero, slabTimeJet_zero]
  | succ j ih =>
    rw [slabTimeJet_succ, hP (j + 1) t ht]
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (hD j t ht)
    exact (hd.congr_of_mem (fun r hr => (ih hr).trans (hP j r hr)) ht).derivWithin
      (uniqueDiffOn_Icc hT t ht)

end

end TorusEuler
