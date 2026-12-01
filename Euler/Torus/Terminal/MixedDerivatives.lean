/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMixedDerivatives.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.TimeJet
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Time and spatial derivatives of a smooth field on a closed time slab commute

For a field `f` smooth on a slab `[a, b] × ℝ³`, `a < b`, time and space derivatives commute on the
whole slab, also at `t = a` and `t = b`, where the time derivative is one-sided.
`TorusEuler.terminal_iteratedDerivWithin_fderiv_comm`: for every `q`, `t ∈ [a, b]` and `x`, the time
derivative of order `q` of `∇ₓ f` within `[a, b]` is the space derivative of that of `f`. The proof
rests on the symmetry of the second derivative within the slab.
`Euler.Torus.Terminal.CoefficientTimeBase`, `Euler.Torus.Terminal.TimeAdvection` and
`Euler.Torus.Terminal.TimeCutoffResidual` use it.

## Motivation

The auxiliary note on terminal smoothness takes the time derivatives of the fields `U_j` at a
fixed spatial point, on the closed interval `[0, S_j]`, and uses throughout that they commute
with spatial derivatives: in the bounds (2.1) for `∂^β ∂ₜⁱ U`, in the identity
`∂ₜ^q ((S_Λ - Id) V) = (S_Λ - Id) ∂ₜ^q V` for the truncation, and in Lemma 1.2. At the two ends of
the interval the time derivatives are one-sided. Does the commutation hold there too? This
module proves it for every field that is smooth on a slab `[a, b] × ℝ³` with `a < b`. It serves
the auxiliary theorem on terminal smoothness.

## The idea

A field that is smooth on the slab has a derivative within the slab, as a function of the pair
`(t, x)`. Its time derivative within `[a, b]` at a fixed `x` and its spatial derivative at a
fixed `t` are the restrictions of that derivative to the time direction and to the spatial
directions. The second derivative within the slab is symmetric at every point of the slab,
because every point of the slab is a limit of interior points. This symmetry, applied to the
time direction and a spatial direction, is the commutation `∂ₜ ∇ₓ f = ∇ₓ ∂ₜ f`, at `t = a` and
`t = b` as well. An induction on the time order gives the statement for every time derivative.

## Main results

* **lemma** `TorusEuler.terminal_iteratedDerivWithin_fderiv_comm`: for `f` smooth on
  `[a, b] × ℝ³`, `a < b`, every `q`, every `t ∈ [a, b]` and every `x`, the time derivative of
  order `q` of `∇ₓ f`, taken within `[a, b]`, is the spatial derivative of the time derivative of
  order `q` of `f`.
* **lemma** `TorusEuler.terminal_derivWithin_fderiv_comm`: the same for one time derivative.
* **lemma** `TorusEuler.terminal_contDiffOn_spaceDerivative`: for such `f`, the field
  `(t, x) ↦ ∇ₓ f(t, x)` is smooth on the slab.

The slices of a field that is smooth on the slab are smooth: `x ↦ f(t, x)` for every `t ∈ [a, b]`
and `t ↦ f(t, x)` on `[a, b]` for every `x`. These are `TorusEuler.contDiff_spatialSlice` and
`TorusEuler.contDiffOn_timeSlice` of `Euler.Torus.Flow.TransportedPhase`.

## Relations

The module uses the time derivatives `TorusEuler.slabTimeJet` with
`TorusEuler.slabTimeJet_smooth`, and Mathlib's symmetry of the second derivative within a set.
The lemmas are used in most modules of this folder that differentiate Eulerian fields in time,
among them `TorusEuler.TerminalMixedJetBound.spaceDerivative` (a bound for the time derivatives
of a field gives one for its gradient), `Euler.Torus.Terminal.TimeAdvection` (the time
derivatives of the advection term), `Euler.Torus.Terminal.TimeCutoffResidual` (the residual of
the truncated field) and `Euler.Torus.Terminal.ParentTime` (the time derivatives of a stage
velocity).

## What stays open

Nothing of interest. Joint smoothness on the closed slab is the hypothesis; for the stages of
the construction it is part of their definition. The commutation is stated for one spatial
derivative; the modules that need more iterate it.
-/

@[expose] public section

open Filter Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {f : ℝ → Vec3 → E}

local notation "I" => Icc a b
local notation "J" => Set.prod (Icc a b) (univ : Set Vec3)

private theorem hasDerivWithinAt_slabTimeSlice
    {g : ℝ × Vec3 → E} (hg : DifferentiableOn ℝ g J)
    {t : ℝ} (ht : t ∈ I) (x : Vec3) :
    HasDerivWithinAt (fun r => g (r, x))
      (fderivWithin ℝ g J (t, x) (1, 0)) I t := by
  have h := (hg (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt.comp t
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasFDerivWithinAt
    (fun r hr => show (r, x) ∈ J from ⟨hr, mem_univ x⟩)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply] using h.hasDerivWithinAt

/-- Spatial differentiation preserves joint smoothness: if `f` is smooth on `[a, b] × ℝ³` with
`a < b`, then `(t, x) ↦ ∇ₓ f(t, x)`, the Fréchet derivative of the slice `f t` at `x`, is smooth
on `[a, b] × ℝ³`. The modules that differentiate gradients of the stage velocities in time use
it. The proof writes the spatial derivative as the derivative of `f` within the slab,
restricted to the spatial directions. -/
theorem terminal_contDiffOn_spaceDerivative (hab : a < b)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => fderiv ℝ (f z.1) z.2) J := by
  let D := fderivWithin ℝ (Function.uncurry f) J
  let L := (ContinuousLinearMap.compL ℝ Vec3 (ℝ × Vec3) E).flip
    (ContinuousLinearMap.inr ℝ ℝ Vec3)
  have hD : ContDiffOn ℝ ∞ D J := hf.fderivWithin
    ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) (by simp)
  apply (L.contDiff.comp_contDiffOn hD).congr
  rintro ⟨t, x⟩ ⟨ht, _⟩
  exact (hasFDerivAt_spatialSlice (hf.differentiableOn (by simp)) ht x).fderiv

/-- A partial time derivative commutes with the spatial Fréchet derivative
at every point of the slab, including both endpoints. In detail: let `f` be smooth on
`[a, b] × ℝ³` with `a < b`. For every `t ∈ [a, b]` and every `x`, the derivative at `t`, within
`[a, b]`, of `r ↦ ∇ₓ f(r, x)` equals the spatial derivative at `x` of
`y ↦ ∂ₜ f(t, y)`, where `∂ₜ` is the derivative within `[a, b]`.
`terminal_iteratedDerivWithin_fderiv_comm` iterates this. The proof expresses both sides by the
second derivative of `f` within the slab, which is symmetric at every point of the slab because
the slab is the closure of its interior. -/
theorem terminal_derivWithin_fderiv_comm (hab : a < b)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J)
    {t : ℝ} (ht : t ∈ I) (x : Vec3) :
    derivWithin (fun r => fderiv ℝ (f r) x) I t =
      fderiv ℝ (fun y => derivWithin (fun r => f r y) I t) x := by
  let D := fderivWithin ℝ (Function.uncurry f) J
  let L := (ContinuousLinearMap.compL ℝ Vec3 (ℝ × Vec3) E).flip
    (ContinuousLinearMap.inr ℝ ℝ Vec3)
  let v : ℝ × Vec3 := (1, 0)
  let B := ContinuousLinearMap.apply ℝ E v
  have hI := uniqueDiffOn_Icc hab
  have hJ := hI.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := Vec3))
  have htJ : (t,x) ∈ J := ⟨ht, mem_univ x⟩
  have hD : ContDiffOn ℝ ∞ D J := hf.fderivWithin hJ (by simp)
  have hDf := hf.differentiableOn (by simp)
  have hDD := hD.differentiableOn (by simp)
  have hleft (r : ℝ) (hr : r ∈ I) :
      fderiv ℝ (f r) x = L (D (r,x)) :=
    (hasFDerivAt_spatialSlice hDf hr x).fderiv
  have hright (y : Vec3) :
      derivWithin (fun r => f r y) I t = B (D (t,y)) :=
    (hasDerivWithinAt_slabTimeSlice hDf ht y).derivWithin (hI t ht)
  have htD := L.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_slabTimeSlice hDD ht x)
  have hxD := B.hasFDerivAt.comp x (hasFDerivAt_spatialSlice hDD ht x)
  rw [(htD.congr_of_mem hleft ht).derivWithin (hI t ht),
    (hxD.congr_of_eventuallyEq (Eventually.of_forall hright)).fderiv]
  have hcl : (t,x) ∈ closure (interior J) := by
    change (t, x) ∈ closure (interior (I ×ˢ (univ : Set Vec3)))
    rw [interior_prod_eq, interior_univ, closure_prod_eq, closure_univ,
      closure_interior_Icc hab.ne]
    exact htJ
  have hsym := (hf (t,x) htJ).isSymmSndFDerivWithinAt
    (show minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) from by simp)
    hJ hcl htJ
  ext y
  exact hsym v (0, y)

/-- A spatial derivative commutes with every time jet on the slab. In detail: let `f` be smooth
on `[a, b] × ℝ³` with `a < b`. For every order `q`, every `t ∈ [a, b]` and every `x`, the time
derivative of order `q` of the field `(r, y) ↦ ∇ₓ f(r, y)`, taken within `[a, b]` at the fixed
point `x`, equals the spatial derivative at `x` of the time derivative of order `q` of `f` at the
time `t`. The bounds for the time derivatives of gradients
(`TerminalMixedJetBound.spaceDerivative`) and of the advection term rest on it. The proof is an
induction on `q` with `terminal_derivWithin_fderiv_comm`, applied to the time derivative of
order `q` of `f`, which is again smooth on the slab. -/
theorem terminal_iteratedDerivWithin_fderiv_comm (hab : a < b)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J) (q : ℕ)
    {t : ℝ} (ht : t ∈ I) (x : Vec3) :
    slabTimeJet a b q (fun r y => fderiv ℝ (f r) y) t x =
      fderiv ℝ (slabTimeJet a b q f t) x := by
  induction q generalizing t with
  | zero =>
    rw [show slabTimeJet a b 0 (fun r y => fderiv ℝ (f r) y) = _
      from slabTimeJet_zero _ _ _]
    rw [slabTimeJet_zero]
  | succ q ih =>
    simp only [slabTimeJet_succ]
    refine (derivWithin_congr (fun r hr => ih hr) (ih ht)).trans ?_
    rw [show slabTimeJet a b (q + 1) f t =
      (fun y => derivWithin (fun r => slabTimeJet a b q f r y) I t) from
        funext (slabTimeJet_succ a b q f t)]
    exact terminal_derivWithin_fderiv_comm hab
      (f := slabTimeJet a b q f)
      (slabTimeJet_smooth hab hf q) ht x

end

end TorusEuler
