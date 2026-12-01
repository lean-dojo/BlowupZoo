/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMaterialDerivative.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LocalizedSeedRegularity
public import Euler.Torus.Terminal.MixedDerivatives

/-!
# The material derivative and time derivatives along the flow

Along a particle path the chain rule turns a time derivative into the material derivative
`Dₜ = ∂ₜ + U·∇`, so `∂ₜ^q (f ∘ X) = (Dₜ^q f) ∘ X` for a field `f` read along the flow `X` of `U`.
`TorusEuler.IsLabelFlowOn.terminal_iteratedDerivWithin_pullback` proves this for `U` and `f` smooth
on a slab `[a, b] × ℝ³`, with derivatives taken within `[a, b]`, so the two ends are included. The
material derivative of order `q` is `TorusEuler.terminalMaterialIterate`.
`Euler.Torus.Terminal.MaterialCoefficientBounds` uses the identity to bound a field read along the
flow.

## Motivation

Section 2 of the auxiliary note uses, in the paragraph on the time derivatives of the
coefficients, that the time derivative of order `l` at a fixed label of a field read along the
flow is the material derivative of order `l` of the field, read along the flow:
`∂ₜˡ (f ∘ X) = (Dₜˡ f) ∘ X` with `Dₜ = ∂ₜ + U·∇`. It applies this to `f = ∇U` and to the
residual of the parent. Does the identity hold on a closed time interval, the two ends
included, for every flow of a smooth velocity? This module defines the material derivative on
a slab and proves the identity. It is the first step of the bounds for the time derivatives of
the coefficients, for the auxiliary theorem on terminal smoothness.

## The idea

Along a particle path `r ↦ X(r)` the chain rule gives
`d/dr f(r, X(r)) = ∂ₜf + ∇f · X'(r) = (∂ₜ f + (U·∇) f)(r, X(r))`, because the path solves
`X' = U(r, X)`. The material derivative of a field that is smooth on the slab is smooth on the
slab, so the argument can be repeated, and an induction on the order gives the identity for all
orders. All time derivatives are taken within the closed interval, so they are one-sided at
its ends, and the chain rule is applied to the derivative of the field within the slab.

## Main results

* **definition** `TorusEuler.terminalMaterialStep`: the material derivative `∂ₜ f + (U·∇) f` of
  a field on a slab `[a, b] × ℝ³`, with the time derivative taken at a fixed point of space
  within `[a, b]`.
* **definition** `TorusEuler.terminalMaterialIterate`: the material derivative of order `q`.
* **lemma** `TorusEuler.terminal_contDiffOn_materialIterate`: if `U` and `f` are smooth on the
  slab, so is every material derivative of `f`.
* **all** `TorusEuler.IsLabelFlowOn.terminal_hasDerivWithinAt_pullback`: for every flow `X` of a
  velocity `U` on `[a, b]`, `a < b`, and every `f` smooth on the slab, the function
  `r ↦ f(r, X(s, r, x))` has the derivative `(Dₜ f)(t, X(s, t, x))` within `[a, b]` at every `t`
  of the interval.
* **all** `TorusEuler.IsLabelFlowOn.terminal_iteratedDerivWithin_pullback`: if moreover `U` is
  smooth on the slab, the derivative of order `q` of that function within `[a, b]` is
  `(Dₜ^q f)(t, X(s, t, x))`, for every `q`.

## Relations

The module uses the path equation of `TorusEuler.IsLabelFlowOn` (`Euler.Torus.Flow`) and the
smoothness of time and space derivatives on a slab
(`TorusEuler.contDiffOn_sliceTimeDerivWithin_Icc`,
`TorusEuler.terminal_contDiffOn_spaceDerivative`). The bound for one material derivative is
`TerminalMixedJetBound.materialStep` (`Euler.Torus.Terminal.CoefficientTimeProduct`), and the
bounds for a field read along the flow, which use the identity of this module, are in
`Euler.Torus.Terminal.MaterialCoefficientBounds`.

## What stays open

Nothing of interest. The statements are identities and smoothness statements, and no bound is
proved here.
-/

@[expose] public section

open Filter Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The material derivative on a closed slab, with spatial points held fixed in
the partial time derivative. In formulas it is `Dₜ f = ∂ₜ f + (U·∇) f`: the time derivative of
`f` at a fixed point of space within `[a, b]`, plus the space derivative of `f` in the direction
of the velocity `U`. The time derivatives of a field read along the flow of `U` are its
material derivatives read along the flow. -/
def terminalMaterialStep (a b : ℝ) (U : Velocity) (f : ℝ → Vec3 → E) : ℝ → Vec3 → E :=
  fun t x => derivWithin (fun s => f s x) (Icc a b) t + fderiv ℝ (f t) x (U t x)

/-- Repeated material derivatives on a closed time slab: `terminalMaterialIterate a b U q f` is
`Dₜ^q f`, the material derivative `terminalMaterialStep a b U` applied `q` times to `f`. -/
def terminalMaterialIterate (a b : ℝ) (U : Velocity) (q : ℕ) (f : ℝ → Vec3 → E) :
    ℝ → Vec3 → E :=
  (terminalMaterialStep a b U)^[q] f

/-- The material derivative of order zero is the field itself. -/
@[simp] theorem terminalMaterialIterate_zero (a b : ℝ) (U : Velocity) (f : ℝ → Vec3 → E) :
    terminalMaterialIterate a b U 0 f = f := rfl

/-- The material derivative of order `q + 1` is the material derivative of the material
derivative of order `q`. -/
@[simp] theorem terminalMaterialIterate_succ (a b : ℝ) (U : Velocity) (q : ℕ)
    (f : ℝ → Vec3 → E) :
    terminalMaterialIterate a b U (q + 1) f =
      terminalMaterialStep a b U (terminalMaterialIterate a b U q f) :=
  Function.iterate_succ_apply' _ q f

variable {a b : ℝ} {f : ℝ → Vec3 → E} {U : Velocity} {X : ℝ → Velocity}

local notation "I" => Icc a b
local notation "J" => Set.prod (Icc a b) (univ : Set Vec3)

/-- Material differentiation preserves joint smoothness in the time and space
coordinates on the closed slab. -/
theorem terminal_contDiffOn_materialStep (hab : a < b)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J) :
    ContDiffOn ℝ ∞ (Function.uncurry (terminalMaterialStep a b U f)) J :=
  (contDiffOn_sliceTimeDerivWithin_Icc hab hf).add
    ((terminal_contDiffOn_spaceDerivative hab hf).clm_apply hU)

/-- Iterated material derivatives of the smooth field are jointly smooth: if the velocity `U` and
the field `f` are smooth in time and space on the slab `[a, b] × ℝ³`, `a < b`, then so is the
material derivative of order `q` of `f`, for every `q`. This allows the material derivative to
be iterated and its time and space derivatives to be bounded. The proof is an induction on `q`
with `terminal_contDiffOn_materialStep`. -/
theorem terminal_contDiffOn_materialIterate (hab : a < b)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J) (q : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (terminalMaterialIterate a b U q f)) J := by
  induction q with
  | zero => simpa only [terminalMaterialIterate_zero] using hf
  | succ q ih =>
    simpa only [terminalMaterialIterate_succ] using terminal_contDiffOn_materialStep hab hU ih

/-- A trajectory converts the material derivative to a within-slab ordinary
derivative, including at the two temporal endpoints. Let `X` be the flow of `U` on `[a, b]`,
`a < b`, and let `f` be smooth on the slab. Then for all `s` and `t` of `[a, b]` and every point
`x`, the function `r ↦ f r (X s r x)`, the field read along the path that is at `x` at the time
`s`, has at `t` the derivative `(Dₜ f)(t, X s t x)` within `[a, b]`, where `Dₜ f` is
`terminalMaterialStep a b U f`. It is the case of one derivative of
`terminal_iteratedDerivWithin_pullback`. The proof is the chain rule for the derivative of `f`
within the slab along the path, whose velocity is `U`. -/
theorem IsLabelFlowOn.terminal_hasDerivWithinAt_pullback (hX : IsLabelFlowOn U X I)
    (hab : a < b) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (x : Vec3) :
    HasDerivWithinAt (fun r => f r (X s r x))
      (terminalMaterialStep a b U f t (X s t x)) I t := by
  let y := X s t x
  let D := fderivWithin ℝ (Function.uncurry f) J (t,y)
  have hDiff := (hf.differentiableOn (by simp) (t,y) ⟨ht, mem_univ y⟩).hasFDerivWithinAt
  have hPath := hDiff.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t I).prodMk (hX.trajectory s hs x t ht))
    (fun r hr => (show (r, X s r x) ∈ J from ⟨hr, mem_univ _⟩))
  have hTime := hDiff.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I y))
    (fun r hr => (show (r,y) ∈ J from ⟨hr, mem_univ y⟩))
  have hSpace := hDiff.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    (Eventually.of_forall fun z => (show (t,z) ∈ J from ⟨ht, mem_univ z⟩))
  have hEq : (1, U t y) = ((1, 0) : ℝ × Vec3) + (0, U t y) := by simp
  have hVal : terminalMaterialStep a b U f t y = D (1, U t y) := by
    unfold terminalMaterialStep
    rw [show derivWithin (fun r => f r y) I t = D (1,0) from
      hTime.derivWithin (uniqueDiffOn_Icc hab t ht)]
    rw [show fderiv ℝ (f t) y = D.comp (ContinuousLinearMap.inr ℝ ℝ Vec3) from hSpace.fderiv]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hEq, map_add]
  rw [hVal]
  exact hPath

/-- The material time jets are exactly the time jets of the label-space
readout of a smooth Eulerian field. Let `X` be the flow of `U` on `[a, b]`, `a < b`, and let `U`
and `f` be smooth on the slab. Then for all `s` and `t` of `[a, b]`, every point `x` and every
`q`, the derivative of order `q` within `[a, b]` of `r ↦ f r (X s r x)` at `t` equals
`(Dₜ^q f)(t, X s t x)`, with `Dₜ^q f = terminalMaterialIterate a b U q f`. In the notation of the
auxiliary note this is `∂ₜ^q (f ∘ X) = (Dₜ^q f) ∘ X`, which the note uses for `f = ∇U` and for
the residual of the parent. The bounds for the time derivatives of a field read along the flow
start from this identity (`TorusEuler.exists_terminalMaterialPullbackCost`). The proof is an
induction on `q` with `terminal_hasDerivWithinAt_pullback`. -/
theorem IsLabelFlowOn.terminal_iteratedDerivWithin_pullback (hX : IsLabelFlowOn U X I)
    (hab : a < b) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J)
    {s : ℝ} (hs : s ∈ I) (q : ℕ) {t : ℝ} (ht : t ∈ I) (x : Vec3) :
    iteratedDerivWithin q (fun r => f r (X s r x)) I t =
      terminalMaterialIterate a b U q f t (X s t x) := by
  induction q generalizing t with
  | zero => simp only [iteratedDerivWithin_zero, terminalMaterialIterate_zero]
  | succ q ih =>
    simp only [iteratedDerivWithin_succ, terminalMaterialIterate_succ]
    refine (derivWithin_congr (fun r hr => ih hr) (ih ht)).trans ?_
    exact (hX.terminal_hasDerivWithinAt_pullback hab
      (terminal_contDiffOn_materialIterate hab hU hf q) hs ht x).derivWithin
      (uniqueDiffOn_Icc hab t ht)

end

end TorusEuler
