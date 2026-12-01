/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.StatementsSmooth
public import NavierStokes.Unforced.Space.Calculus
import PDE.Analysis.Calculus.SpaceTime.TimeFirst
public import PDE.Analysis.Scalar.Sums
public import PDE.Analysis.Topology.Continuity

/-!
# A smooth solution with periodic velocity can be given a periodic pressure

The breakdown statement on the torus asks only the velocity to be periodic, but the mild theory
there needs a periodic pressure too. `Breakdown.Periodic.movingFrameReduction` closes the gap: every
smooth solution with viscosity one from `u₀` and periodic velocity can be replaced by one from the
same `u₀` whose velocity and pressure are both periodic. The new velocity is
`u(t, x + h(t)) + g(t)`, in a frame that moves with the velocity `-g`.
`NavierStokes.Unforced.Torus.Reduction` passes it to
`Breakdown.Periodic.breakdownOnTorus_of_blowup`.

## Motivation

The breakdown statement on the torus asks only the velocity to be periodic, while the mild
theory on the torus needs a periodic pressure. Does this difference matter? This module shows
that it does not: a smooth solution with periodic velocity can be replaced by one with the
same initial data, periodic velocity and periodic pressure. This is the proposition
`Breakdown.Periodic.MovingFrameReduction`, used in the last step of the torus chain
(question `unforced`).

## The idea

If `u` is periodic, the momentum equation shows that `∇p` is periodic, so
`p(t, x + eᵢ) - p(t, x)` does not depend on `x`. The pressure is a periodic function plus
`a(t)·x` with `aᵢ(t) = p(t, eᵢ) - p(t, 0)`. Let `g' = a` with `g(0) = 0`, and `h' = -g` with
`h(0) = 0`. Then `u'(t, x) = u(t, x + h(t)) + g(t)` and
`p'(t, x) = p(t, x + h(t)) - a(t)·(x + h(t))` solve the equations: the frame moves with the
velocity `-g`, and the added velocity `g` absorbs the linear part of the pressure. The new
velocity and the new pressure are periodic, and the data at `t = 0` are unchanged. The
identity for the pressure at `t = 0` follows from the one for `t > 0` by continuity.

## Main results

* **all** `Breakdown.Periodic.movingFrameReduction`: for every smooth solution `(u, p)` with
  viscosity one from `u₀` whose velocity is periodic at every time `t ≥ 0` there is a smooth
  solution `(u', p')` with viscosity one from the same `u₀` whose velocity and pressure are
  periodic at every time `t ≥ 0`.
* **all** `Breakdown.Periodic.MovingFrame.Internal.pressure_shift`: for such a solution and
  `t ≥ 0`, `p(t, x + eᵢ) = p(t, x) + (p(t, eᵢ) - p(t, 0))`.
* **definition** `Breakdown.Periodic.MovingFrame.Internal.linearPart`: the vector `a(t)` with
  the components `p(t, eᵢ) - p(t, 0)`.
* **general lemma** `Breakdown.Periodic.MovingFrame.Internal.antideriv`: a smooth curve on `[0, ∞)`
  has a smooth antiderivative on `[0, ∞)` that vanishes at `0`.
* **general lemma** `Breakdown.Periodic.MovingFrame.Internal.along_hasDerivAt`: the time derivative
  of `f(t, x + h(t))` for `f` smooth on `[0, ∞) × ℝ³` and `h` differentiable.
* **general lemma** `Breakdown.Periodic.MovingFrame.Internal.gradient_shift`: the gradient of
  `z ↦ q(z + a) - w·(z + a)` is the shifted gradient of `q` minus `w`.
* and 13 further lemmas.

## Relations

The proposition and `Breakdown.Periodic.IsPeriodic` are defined in
`NavierStokes.Unforced.Torus.StatementsSmooth`. `NavierStokes.Unforced.Torus.Reduction`
passes the result to `Breakdown.Periodic.breakdownOnTorus_of_blowup`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusDrift` reuses the internal lemmas.

The module uses the shared lemmas `PDE.Analysis.apply_zero_eq_zero_of_continuousOn_Ici` of
`PDE.Analysis.Topology.Continuity`.

## What stays open

Nothing: the statement is proved for every smooth solution with periodic velocity.
-/

open PDE.Analysis

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace MovingFrame.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem time_contDiffOn {f : ℝ → Space → E}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) (Ici 0 ×ˢ univ)) (y : Space) :
    ContDiffOn ℝ ∞ (fun τ => f τ y) (Ici 0) :=
  hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hτ => mk_mem_prod hτ (mem_univ _)

theorem joint_hasFDerivAt {f : ℝ → Space → E}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (y : Space) :
    HasFDerivAt (fun z : ℝ × Space => f z.1 z.2)
      (fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, y)) (t, y) :=
  ((hf.contDiffAt (prod_mem_nhds (Ici_mem_nhds ht) univ_mem)).differentiableAt
    (by simp)).hasFDerivAt

theorem time_hasDerivAt {f : ℝ → Space → E}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (y : Space) :
    HasDerivAt (fun τ => f τ y) (fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, y) (1, 0)) t :=
  (joint_hasFDerivAt hf ht y).comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)) rfl

theorem space_fderiv {f : ℝ → Space → E}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (y : Space) :
    fderiv ℝ (f t) y = (fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, y)).comp
      (ContinuousLinearMap.inr ℝ ℝ Space) :=
  ((joint_hasFDerivAt hf ht y).comp y (hasFDerivAt_prodMk_right t y)).fderiv

/-- The time derivative of `f(t, x + h(t))` is `∂ₜf(t, x + h(t))` plus the derivative of `f(t, ·)`
at `x + h(t)` applied to `v`. Here `f` is smooth on `[0, ∞) × ℝ³`, `t > 0`, and `h` has the
derivative `v` at `t`. -/
theorem along_hasDerivAt {f : ℝ → Space → E}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (x : Space) {h : ℝ → Space} {v : Space} (hh : HasDerivAt h v t) :
    HasDerivAt (fun τ => f τ (x + h τ))
      (deriv (fun τ => f τ (x + h t)) t + fderiv ℝ (f t) (x + h t) v) t := by
  rw [(time_hasDerivAt hf ht _).deriv, space_fderiv hf ht, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact (joint_hasFDerivAt hf ht (x + h t)).comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk (hh.const_add x)) rfl

theorem fderiv_shift (f : Space → E) (a : Space) (b : E) (x : Space) :
    fderiv ℝ (fun z => f (z + a) + b) x = fderiv ℝ f (x + a) := by
  rw [fderiv_add_const, fderiv_comp_add_right]

theorem iteratedFDeriv_shift {f : Space → E} (hf : ContDiff ℝ ∞ f) (a : Space) (b : E)
    (x : Space) :
    iteratedFDeriv ℝ 2 (fun z => f (z + a) + b) x = iteratedFDeriv ℝ 2 f (x + a) := by
  have h1 : ContDiff ℝ 2 (fun z => f (z + a)) :=
    (contDiff_infty.1 hf 2).comp (contDiff_id.add contDiff_const)
  have h2 : (fun z => f (z + a) + b) = (fun z => f (z + a)) + fun _ => b := rfl
  rw [h2, iteratedFDeriv_add_apply h1.contDiffAt contDiffAt_const, iteratedFDeriv_comp_add_right,
    iteratedFDeriv_const_of_ne (n := 2) (by norm_num), Pi.zero_apply, add_zero]

theorem eq_of_apply_unitVector {A B : Space →L[ℝ] ℝ} (h : ∀ i, A (unitVector i) = B (unitVector i)) :
    A = B := by
  have : (A : Space →ₗ[ℝ] ℝ) = (B : Space →ₗ[ℝ] ℝ) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => by simpa [unitVector] using h i
  exact ContinuousLinearMap.coe_injective this

theorem pressure_shift_pos {u₀ : Space → Space} {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (hs : IsSmoothSolution 1 u₀ u p) (hu : ∀ t ≥ 0, IsPeriodic (u t)) {t : ℝ} (ht : 0 < t)
    (i : Fin 3) (x : Space) :
    p t (x + unitVector i) - p t x = p t (unitVector i) - p t 0 := by
  have hper : (fun z => u t (z + unitVector i)) = u t := funext (hu t ht.le i)
  have hgrad : ∀ w, gradientAt (p t) w = (1 : ℝ) • sumSecondPartialsAt (u t) w -
      (deriv (fun τ => u τ w) t + advectionAt (u t) w) := fun w => by
    rw [hs.momentum t ht w]; abel
  have hdt : ∀ w, deriv (fun τ => u τ (w + unitVector i)) t = deriv (fun τ => u τ w) t :=
    fun w => Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun τ hτ => hu τ (le_of_lt hτ) i w)
  have hfd : ∀ w, fderiv ℝ (u t) (w + unitVector i) = fderiv ℝ (u t) w := fun w => by
    conv_rhs => rw [← hper]
    rw [fderiv_comp_add_right]
  have hssp : ∀ w, sumSecondPartialsAt (u t) (w + unitVector i) = sumSecondPartialsAt (u t) w := fun w => by
    conv_rhs => rw [← hper]
    simp only [sumSecondPartialsAt, iteratedFDeriv_comp_add_right]
  have hg : ∀ w, gradientAt (p t) (w + unitVector i) = gradientAt (p t) w := fun w => by
    rw [hgrad, hgrad (w := w), hssp, hdt]
    simp only [advectionAt, hfd, hu t ht.le i w]
  have hd : Differentiable ℝ (p t) := (ContDiffOn.contDiff_prodMk_right hs.smooth_pressure ht.le).differentiable (by simp)
  have hsh : Differentiable ℝ (fun z => p t (z + unitVector i)) :=
    hd.comp (differentiable_id.add_const _)
  have hφd : Differentiable ℝ (fun z => p t (z + unitVector i) - p t z) := hsh.sub hd
  have hφ : ∀ w, fderiv ℝ (fun z => p t (z + unitVector i) - p t z) w = 0 := fun w => by
    rw [fderiv_fun_sub (hsh w) (hd w), fderiv_comp_add_right, sub_eq_zero]
    exact eq_of_apply_unitVector fun j => by rw [← gradientAt_apply, ← gradientAt_apply, hg]
  have := is_const_of_fderiv_eq_zero hφd hφ x 0
  simp only [zero_add] at this
  exact this

/-- The pressure `p` of a smooth solution with periodic velocity satisfies
`p(t, x + eᵢ) = p(t, x) + (p(t, eᵢ) - p(t, 0))` for `t ≥ 0`. The solution has viscosity one, and its
velocity is periodic at every time `t ≥ 0`. -/
theorem pressure_shift {u₀ : Space → Space} {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (hs : IsSmoothSolution 1 u₀ u p) (hu : ∀ t ≥ 0, IsPeriodic (u t)) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 3) (x : Space) :
    p t (x + unitVector i) = p t x + (p t (unitVector i) - p t 0) := by
  rcases ht.lt_or_eq with ht | rfl
  · linarith [pressure_shift_pos hs hu ht i x]
  · have hc := time_contDiffOn hs.smooth_pressure
    have := apply_zero_eq_zero_of_continuousOn_Ici
      (ψ := fun τ => p τ (x + unitVector i) - p τ x - (p τ (unitVector i) - p τ 0))
      (((hc _).continuousOn.sub (hc _).continuousOn).sub
        ((hc _).continuousOn.sub (hc _).continuousOn))
      (fun τ hτ => by linarith [pressure_shift_pos hs hu hτ i x])
    linarith

/-- A smooth curve on `[0, ∞)` has a smooth antiderivative on `[0, ∞)` that vanishes at `0`. -/
theorem antideriv {a : ℝ → Space} (ha : ContDiffOn ℝ ∞ a (Ici 0)) :
    ∃ b : ℝ → Space, b 0 = 0 ∧ (∀ t, 0 < t → HasDerivAt b (a t) t) ∧
      ContDiffOn ℝ ∞ b (Ici 0) := by
  have hcont : Continuous (fun s => a (max s 0)) :=
    ha.continuousOn.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
  have hd : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, a (max s 0)) (a (max t 0)) t :=
    fun t => (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, a (max s 0), by simp,
    fun t ht => by simpa [max_eq_left ht.le] using hd t, ?_⟩
  rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t _ => (hd t).differentiableAt.differentiableWithinAt, ha.congr fun t ht => ?_⟩
  rw [(hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht), max_eq_left ht]

/-- The vector `a(t)` with the components `p(t, eᵢ) - p(t, 0)`. -/
def linearPart (p : ℝ → Space → ℝ) (t : ℝ) : Space :=
  ∑ j, (p t (unitVector j) - p t 0) • unitVector j

theorem inner_linearPart (p : ℝ → Space → ℝ) (t : ℝ) (i : Fin 3) :
    inner ℝ (linearPart p t) (unitVector i) = p t (unitVector i) - p t 0 := by
  simp [linearPart, unitVector, sum_inner, inner_smul_left, EuclideanSpace.inner_single_left]

theorem sum_inner_linearPart (p : ℝ → Space → ℝ) (t : ℝ) :
    ∑ i, inner ℝ (linearPart p t) (unitVector i) • unitVector i = linearPart p t := by
  simp only [inner_linearPart]
  rfl

/-- For a differentiable `q`, the gradient of `z ↦ q(z + a) - w·(z + a)` at `x` is the gradient of
`q` at `x + a` minus `w`. -/
theorem gradient_shift {q : Space → ℝ} (hq : Differentiable ℝ q) (a w x : Space) :
    gradientAt (fun z => q (z + a) - inner ℝ w (z + a)) x =
      gradientAt q (x + a) - ∑ i, inner ℝ w (unitVector i) • unitVector i := by
  have hd : HasFDerivAt (fun z => q (z + a) - inner ℝ w (z + a))
      (fderiv ℝ q (x + a) - innerSL ℝ w) x :=
    ((hasFDerivAt_comp_add_right a).2 (hq (x + a)).hasFDerivAt).sub
      ((hasFDerivAt_comp_add_right (f := ⇑(innerSL ℝ w)) a).2 (innerSL ℝ w).hasFDerivAt)
  simp only [gradientAt, hd.fderiv, sub_apply, innerSL_apply_apply, sub_smul,
    Finset.sum_sub_distrib]

end MovingFrame.Internal

open MovingFrame.Internal

/-- A smooth solution with periodic velocity can be replaced by one whose pressure is periodic too.
In full: for every smooth solution `(u, p)` with viscosity one from `u₀` with `u(t)` periodic for
all `t ≥ 0` there is a smooth solution `(u', p')` with viscosity one from `u₀` with `u'(t)` and
`p'(t)` periodic for all `t ≥ 0`. The proof takes `a(t) = linearPart p t`, antiderivatives `g' = a`
and `h' = -g` that vanish at `0`, and sets `u'(t, x) = u(t, x + h(t)) + g(t)` and
`p'(t, x) = p(t, x + h(t)) - a(t)·(x + h(t))`, where
`Breakdown.Periodic.MovingFrame.Internal.pressure_shift` makes `p'` periodic. -/
theorem movingFrameReduction : MovingFrameReduction := by
  intro u₀ u p hs hu
  have hcs : ContDiffOn ℝ ∞ (fun t => linearPart p t) (Ici 0) := by
    unfold linearPart
    exact ContDiffOn.sum fun j _ =>
      ((time_contDiffOn hs.smooth_pressure _).sub (time_contDiffOn hs.smooth_pressure _)).smul
        contDiffOn_const
  obtain ⟨g, hg0, hg', hgs⟩ := antideriv hcs
  obtain ⟨h, hh0, hh', hhs⟩ := antideriv (a := fun t => -g t) hgs.neg
  have hfst : MapsTo (Prod.fst : ℝ × Space → ℝ) (Ici 0 ×ˢ univ) (Ici 0) := fun z hz => hz.1
  have hΦ : ContDiffOn ℝ ∞ (fun z : ℝ × Space => (z.1, z.2 + h z.1)) (Ici 0 ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add (hhs.comp contDiffOn_fst hfst))
  have hmaps : MapsTo (fun z : ℝ × Space => (z.1, z.2 + h z.1)) (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) :=
    fun z hz => mk_mem_prod hz.1 (mem_univ _)
  refine ⟨fun t x => u t (x + h t) + g t,
    fun t x => p t (x + h t) - inner ℝ (linearPart p t) (x + h t), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (hs.smooth_velocity.comp hΦ hmaps).add (hgs.comp contDiffOn_fst hfst)
  · exact (hs.smooth_pressure.comp hΦ hmaps).sub ((hcs.comp contDiffOn_fst hfst).inner ℝ
      (contDiffOn_snd.add (hhs.comp contDiffOn_fst hfst)))
  · intro x
    simp only [hh0, hg0, add_zero, hs.initial]
  · intro t ht x
    beta_reduce
    have hD : deriv (fun τ => u τ (x + h τ) + g τ) t = deriv (fun τ => u τ (x + h t)) t +
        fderiv ℝ (u t) (x + h t) (-g t) + linearPart p t :=
      ((along_hasDerivAt hs.smooth_velocity ht x (hh' t ht)).add (hg' t ht)).deriv
    have hA : advectionAt (fun z => u t (z + h t) + g t) x =
        fderiv ℝ (u t) (x + h t) (u t (x + h t)) + fderiv ℝ (u t) (x + h t) (g t) := by
      rw [advectionAt, fderiv_shift, map_add]
    have hL : sumSecondPartialsAt (fun z => u t (z + h t) + g t) x = sumSecondPartialsAt (u t) (x + h t) := by
      simp only [sumSecondPartialsAt, iteratedFDeriv_shift (ContDiffOn.contDiff_prodMk_right hs.smooth_velocity ht.le)]
    have hG : gradientAt (fun z => p t (z + h t) - inner ℝ (linearPart p t) (z + h t)) x =
        gradientAt (p t) (x + h t) - linearPart p t := by
      rw [gradient_shift ((ContDiffOn.contDiff_prodMk_right hs.smooth_pressure ht.le).differentiable (by simp)),
        sum_inner_linearPart]
    rw [hD, hA, hL, hG, map_neg]
    exact add_neg_add_add_eq_sub_sub _ _ _ _ _ _ (hs.momentum t ht (x + h t))
  · intro t ht x
    simp only [divergenceAt, fderiv_shift]
    exact hs.incompressible t ht (x + h t)
  · intro t ht i x
    simp only
    rw [add_right_comm x (unitVector i) (h t), hu t ht i]
  · intro t ht i x
    simp only
    rw [add_right_comm x (unitVector i) (h t), pressure_shift hs hu ht i (x + h t), inner_add_right,
      inner_linearPart]
    ring

end Breakdown.Periodic
