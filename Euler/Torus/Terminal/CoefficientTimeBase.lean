/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalCoefficientTimeBase.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.CoframeDerivativeBounds
public import Euler.Torus.Terminal.MaterialDerivative

/-!
# Bounds for the time derivatives of a field with all its space derivatives

A field `f(t, x)` on `[a, b] × ℝ³` has a bound of time order `q` when its time derivatives of order
`i ≤ q` have space derivatives of order `n` at most `C n * A * D ^ (p * n)`, with an amplitude `A`
independent of `n`. `TorusEuler.TerminalMixedJetBound` is this predicate, and by
`TorusEuler.TerminalMixedJetBound.spaceDerivative` a space derivative of a smooth field multiplies
`A` by `D ^ p`. `Euler.Torus.Terminal.CoefficientTimeProduct` and about twenty more modules state
their bounds with it.

## Motivation

The proof of the auxiliary theorem on terminal smoothness bounds, for each `q`, the time
derivatives up to the order `q` of the parent velocity, of its residual and of the coefficients
of the step, together with all their space derivatives (Section 2 of the auxiliary note, the
paragraphs on the time derivatives of the parent and of the coefficients, with the bound (2.1)).
In which form can such bounds be stated so that sums, linear maps, derivatives, products and
compositions with the flow preserve the form? This module defines the form and proves the
linear rules.

## The idea

The note calls a bound `C μ^a`, with `μ` the frequency of the parent, an old-parent polynomial,
and it insists that the exponent `a` depends on the number of time derivatives but not on the
number of space derivatives: no space derivative is spent on a time derivative. The predicate of
this module records exactly that. A field `f(t, x)` satisfies it when every time derivative of
order `i ≤ q`, taken at a fixed point of space inside the closed time interval `[a, b]`, has its
space derivative of order `n` bounded by `C n * A * D ^ (p * n)`: an amplitude `A` that does not
depend on `n`, a constant `C n` that depends only on `n`, and a fixed number `p` of powers of
the scale `D` for each space derivative. A space derivative of the field then multiplies the
amplitude by `D ^ p`, a time derivative uses one of the `q` orders, and sums and bounded linear
maps change only the constants.

## Main results

* **definition** `TorusEuler.TerminalMixedJetBound`: the predicate
  `‖Dₓⁿ ∂ₜⁱ f(t, x)‖ ≤ C n * A * D ^ (p * n)` for all `i ≤ q`, all `n`, all `t ∈ [a, b]` and
  all `x`, where the time derivatives are taken within `[a, b]` at a fixed `x`.
* **lemma** `TorusEuler.TerminalMixedJetBound.spaceDerivative`: if `f` is smooth on the slab and
  satisfies the bound, its space derivative satisfies it with the amplitude `A * D ^ p` and the
  constants `C (n + 1)`.
* **lemma** `TorusEuler.TerminalMixedJetBound.timeDerivative`: a bound of time order `q + 1` for
  `f` is a bound of time order `q` for `∂ₜf`.
* **lemma** `TorusEuler.TerminalMixedJetBound.add`: two smooth fields with bounds of the same
  amplitude have a sum with the sum of the constants.
* **lemma** `TorusEuler.TerminalMixedJetBound.apply_clm`: a bounded linear map `L` applied to a
  smooth field multiplies the constants by `‖L‖`.
* **lemma** `TorusEuler.TerminalMixedJetBound.of_zero`: a bound for the space derivatives at each
  time is a bound of time order `0`.

The lemmas `mono_order`, `mono_amplitude`, `mono_constant`, `mono_slope` and `congr` say that the
predicate is monotone in each of its parameters and depends only on the values of the field on
the slab.

## Relations

The time derivative at a fixed point is `TorusEuler.slabTimeJet` (`Euler.Torus.Terminal.TimeJet`),
and the commutation of time and space derivatives is
`TorusEuler.terminal_iteratedDerivWithin_fderiv_comm` (`Euler.Torus.Terminal.MixedDerivatives`).
The nonlinear rules are in the modules that import this one:
`TerminalMixedJetBound.bilinear` and `TerminalMixedJetBound.materialStep`
(`Euler.Torus.Terminal.CoefficientTimeProduct`), `TorusEuler.terminalMixedJetBound_of_linearODE`
(`Euler.Torus.Terminal.CoefficientTimeEvolution`) and
`TorusEuler.exists_terminalMaterialPullbackCost` (`Euler.Torus.Terminal.MaterialCoefficientBounds`).
The first fields that satisfy the predicate are the velocity and the residual of a stage
(`InductiveEulerStage.exists_terminalParentTime_bounds` in `Euler.Torus.Terminal.ParentTime`).

## What stays open

The predicate, or a pointwise bound of the same form, is a hypothesis in every statement of
this module. Nothing here produces a bound for a field of the construction. The scale `D`, the
amplitude and the constants are arbitrary real numbers, constrained only by the sign conditions
that each lemma states.
-/

@[expose] public section

open Filter Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The spatial derivative rate has fixed slope `p` in the spatial order.
The factor `A` is independent of that order. In detail, `TerminalMixedJetBound a b q p D A C f`
is a bound for the time derivatives up to the order `q` of a field `f(t, x)`, with all their
space derivatives: for every `i ≤ q`, every `n`, every time `t` of `[a, b]` and every point `x`,
the space derivative of order `n` of the time derivative of order `i` of `f` has norm at most
`C n * A * D ^ (p * n)`. The time derivative is `slabTimeJet`: it is taken at a fixed point of
space, within the closed interval. In the applications `D` is the frequency `μ` of the parent
or a power of it, and `A` is what the auxiliary note calls an old-parent polynomial. The bound
(2.1) of the note for the parent velocity is the case `D = μ`, `p = 5`. All estimates for the
time derivatives of the parent and of the coefficients of a step are stated with this
predicate. -/
def TerminalMixedJetBound (a b : ℝ) (q p : ℕ) (D A : ℝ) (C : ℕ → ℝ)
    (f : ℝ → Vec3 → E) : Prop :=
  ∀ i ≤ q, ∀ n, ∀ t ∈ Icc a b, ∀ x,
    ‖iteratedFDeriv ℝ n (slabTimeJet a b i f t) x‖ ≤ C n * A * D ^ (p * n)

namespace TerminalMixedJetBound

variable {a b D A A' : ℝ} {p p' q q' : ℕ} {C C' : ℕ → ℝ}
  {f : ℝ → Vec3 → E}

/-- A bound for the time derivatives up to the order `q` is a bound up to every smaller order
`q'`. -/
theorem mono_order (h : TerminalMixedJetBound a b q p D A C f) (hq : q' ≤ q) :
    TerminalMixedJetBound a b q' p D A C f :=
  fun i hi => h i (hi.trans hq)

/-- The amplitude may be enlarged: for `0 ≤ D` and nonnegative constants, a bound with the
amplitude `A` gives the bound with every `A' ≥ A`. -/
theorem mono_amplitude (h : TerminalMixedJetBound a b q p D A C f)
    (hD : 0 ≤ D) (hC : ∀ n, 0 ≤ C n) (hA : A ≤ A') :
    TerminalMixedJetBound a b q p D A' C f := by
  intro i hi n t ht x
  exact (h i hi n t ht x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (hC n)) (pow_nonneg hD _))

/-- The constants may be enlarged: for `0 ≤ D` and `0 ≤ A`, a bound with the constants `C` gives
the bound with every sequence `C'` such that `C n ≤ C' n` for all `n`. -/
theorem mono_constant (h : TerminalMixedJetBound a b q p D A C f)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hC : ∀ n, C n ≤ C' n) :
    TerminalMixedJetBound a b q p D A C' f := by
  intro i hi n t ht x
  exact (h i hi n t ht x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC n) hA) (pow_nonneg hD _))

/-- The slope may be enlarged: for `1 ≤ D`, `0 ≤ A` and nonnegative constants, a bound with `p`
powers of `D` for each space derivative gives the bound with every `p' ≥ p`. -/
theorem mono_slope (h : TerminalMixedJetBound a b q p D A C f)
    (hD : 1 ≤ D) (hA : 0 ≤ A) (hC : ∀ n, 0 ≤ C n) (hp : p ≤ p') :
    TerminalMixedJetBound a b q p' D A C f := by
  intro i hi n t ht x
  exact (h i hi n t ht x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.mul_le_mul_right n hp))
      (mul_nonneg (hC n) hA))

/-- The predicate depends only on the values of the field on the slab: if `f` and `g` agree at
every time of `[a, b]` and every point, a bound for `f` is the same bound for `g`. -/
theorem congr (h : TerminalMixedJetBound a b q p D A C f) {g : ℝ → Vec3 → E}
    (hEq : ∀ t ∈ Icc a b, ∀ x, f t x = g t x) :
    TerminalMixedJetBound a b q p D A C g := by
  intro i hi n t ht x
  have hfun : slabTimeJet a b i f t = slabTimeJet a b i g t := by
    funext y
    exact iteratedDerivWithin_congr (fun r hr => hEq r hr y) ht
  rw [← hfun]
  exact h i hi n t ht x

/-- A bound of the form `C n * A * D ^ (p * n)` for the space derivatives of order `n` of
`g t`, at every time `t` of `[a, b]`, is the bound of time order `0`. This is how the bounds for
the space derivatives of a coefficient, proved for the main theorem, start the induction on the
time order. The proof unfolds the definition, since the time derivative of order `0` is the
field itself. -/
theorem of_zero {g : ℝ → Vec3 → E} (h : ∀ n t, t ∈ Icc a b → ∀ x,
    ‖iteratedFDeriv ℝ n (g t) x‖ ≤ C n * A * D ^ (p * n)) :
    TerminalMixedJetBound a b 0 p D A C g := by
  intro i hi n t ht x
  have hi' : i = 0 := by omega
  simpa only [hi', slabTimeJet_zero] using h n t ht x

/-- The space derivative of a bounded field is bounded with one more factor `D ^ p`: if `f` is
smooth on the slab `[a, b] × ℝ³`, with `a < b`, and satisfies the bound with the amplitude `A`
and the constants `C`, then `(t, x) ↦ Dₓf(t, x)` satisfies it with the amplitude `A * D ^ p` and
the constants `n ↦ C (n + 1)`. The gradient of the velocity and the advection term of a material
derivative are bounded with it. The proof exchanges the space derivative with the time
derivatives and uses the bound for `f` at the spatial order `n + 1`. -/
theorem spaceDerivative (h : TerminalMixedJetBound a b q p D A C f)
    (hab : a < b) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3))) :
    TerminalMixedJetBound a b q p D (A * D ^ p) (fun n => C (n + 1))
      (fun t x => fderiv ℝ (f t) x) := by
  intro i hi n t ht x
  have hcomm : slabTimeJet a b i (fun r y => fderiv ℝ (f r) y) t =
      fderiv ℝ (slabTimeJet a b i f t) :=
    funext (terminal_iteratedDerivWithin_fderiv_comm hab hf i ht)
  rw [hcomm, norm_iteratedFDeriv_fderiv]
  have heq : p * (n + 1) = p + p * n := by rw [Nat.mul_succ, Nat.add_comm]
  simpa only [heq, pow_add, mul_assoc] using h i hi (n + 1) t ht x

/-- A time derivative uses one time order: a bound of time order `q + 1` for `f` is the bound of
time order `q`, with the same amplitude and constants, for the time derivative of `f` taken at a
fixed point of space within `[a, b]`. It bounds the first term of a material derivative. The
proof is the definition of the iterated time derivative. -/
theorem timeDerivative (h : TerminalMixedJetBound a b (q + 1) p D A C f) :
    TerminalMixedJetBound a b q p D A C
      (fun t x => derivWithin (fun r => f r x) (Icc a b) t) := by
  intro i hi n t ht x
  rw [← slabTimeJet_succ' a b i f]
  exact h (i + 1) (Nat.succ_le_succ hi) n t ht x

/-- The sum of two bounded fields is bounded with the sum of the constants: if `f` and `g` are
smooth on the slab, with `a < b`, and satisfy the bounds with the same amplitude `A` and the
constants `C` and `C'`, then `f + g` satisfies the bound with `A` and the constants
`n ↦ C n + C' n`. It adds the two terms of a material derivative. The proof uses that the time
derivatives of a sum of smooth fields are the sums of the time derivatives. -/
theorem add {g : ℝ → Vec3 → E} (hf : TerminalMixedJetBound a b q p D A C f)
    (hg : TerminalMixedJetBound a b q p D A C' g)
    (hab : a < b)
    (hfreg : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3)))
    (hgreg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc a b ×ˢ (univ : Set Vec3))) :
    TerminalMixedJetBound a b q p D A (fun n => C n + C' n) (fun t x => f t x + g t x) := by
  intro i hi n t ht x
  have htime : slabTimeJet a b i (fun r y => f r y + g r y) t =
      fun y => slabTimeJet a b i f t y + slabTimeJet a b i g t y := by
    funext y
    exact iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hab)
      ((contDiffOn_timeSlice hfreg y).contDiffWithinAt ht |>.of_le (by simp))
      ((contDiffOn_timeSlice hgreg y).contDiffWithinAt ht |>.of_le (by simp))
  rw [htime, fun_iteratedFDeriv_add_apply]
  · calc
      _ ≤ ‖iteratedFDeriv ℝ n (slabTimeJet a b i f t) x‖ +
          ‖iteratedFDeriv ℝ n (slabTimeJet a b i g t) x‖ := norm_add_le _ _
      _ ≤ C n * A * D ^ (p * n) + C' n * A * D ^ (p * n) :=
        add_le_add (hf i hi n t ht x) (hg i hi n t ht x)
      _ = _ := by ring
  · exact (slabTimeJet_slice_smooth hab hfreg i ht).contDiffAt.of_le (by simp)
  · exact (slabTimeJet_slice_smooth hab hgreg i ht).contDiffAt.of_le (by simp)

/-- Composition with one bounded linear map commutes with closed-slab time jets. -/
theorem slabTimeJet_apply_clm {g : ℝ → Vec3 → E} (L : E →L[ℝ] F)
    (hab : a < b)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc a b ×ˢ (univ : Set Vec3)))
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc a b) (x : Vec3) :
    slabTimeJet a b i (fun t y => L (g t y)) t x = L (slabTimeJet a b i g t x) := by
  induction i generalizing t with
  | zero => simp only [slabTimeJet, iteratedDerivWithin_zero]
  | succ i ih =>
    simp only [slabTimeJet_succ]
    refine (derivWithin_congr (fun r hr => ih hr) (ih ht)).trans ?_
    have h := L.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_slabTimeJet hab hg i ht x)
    simpa only [slabTimeJet_succ, Function.comp_apply, Function.comp_def] using h.derivWithin (uniqueDiffOn_Icc hab t ht)

/-- A bounded linear map preserves the bound up to its norm: if `f` is smooth on the slab, with
`a < b`, and satisfies the bound with the amplitude `A` and the constants `C`, then
`(t, x) ↦ L (f t x)` satisfies it with `A` and the constants `n ↦ ‖L‖ * C n`. It is applied to
transposes, to evaluations at a fixed vector and to multiples. The proof moves `L` through the
time derivatives with `slabTimeJet_apply_clm` and through the space derivatives. -/
theorem apply_clm (hf : TerminalMixedJetBound a b q p D A C f)
    (hab : a < b)
    (hfreg : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3)))
    (L : E →L[ℝ] F) :
    TerminalMixedJetBound a b q p D A (fun n => ‖L‖ * C n) (fun t x => L (f t x)) := by
  intro i hi n t ht x
  have heq : slabTimeJet a b i (fun t y => L (f t y)) t = L ∘ slabTimeJet a b i f t :=
    funext (slabTimeJet_apply_clm L hab hfreg i ht)
  rw [heq]
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n (slabTimeJet a b i f t) x‖ :=
      L.norm_iteratedFDeriv_comp_left (slabTimeJet_slice_smooth hab hfreg i ht).contDiffAt (by simp)
    _ ≤ ‖L‖ * (C n * A * D ^ (p * n)) := mul_le_mul_of_nonneg_left (hf i hi n t ht x) (norm_nonneg _)
    _ = _ := by ring

end TerminalMixedJetBound

end

end TorusEuler
