/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTimeGraphCalculus.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LocalizedSeedRegularity
public import Euler.Torus.Hierarchy.PhysicalGraph
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The Leibniz rule in time and the material derivative of a profile on the graph of the flow

Two rules of calculus hold for derivatives within a closed time interval: the Leibniz rule, and
`(∂ₜ + U·∇)(f♮) = (∂ₜf)♮` for a profile `f` read on the graph of the flow.
`TorusEuler.iteratedDerivWithin_bilinear`: for a continuous bilinear `B` and `f`, `g` smooth on a
set `S` with unique derivatives, the derivative of order `q` of `B(f,g)` within `S` is
`∑_{i≤q} C(q,i) B(f^(i), g^(q-i))`. `TorusEuler.HierarchySmoothProfile.slabTimePartial_graphRead` is
the second rule, for a smooth periodic velocity `U` with its label flow.
`Euler.Torus.Terminal.CoefficientTimeProduct` and four more modules use the first;
`Euler.Torus.Terminal.TimeGraphBounds` iterates the second.

## Motivation

Two rules of calculus carry the time derivatives through the auxiliary note on terminal
smoothness. The first is the Leibniz rule: a time derivative of a product is distributed over
its factors, and the note uses this at every product, with the factorial weights of its norms
`J_q` chosen so that the rule becomes a convolution. The second is the second chain rule of (3.1)
of the paper, `(∂ₜ + U·∇)(f♮) = (∂ₜf)♮`, which the note iterates in its paragraph on the two
inverses in Section 2: the derivative along the flow of the field of a profile is the field of
the time derivative of the profile. In which form do these rules hold for derivatives within a
closed time interval, end points included? This module proves both. The module serves the
auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

The Leibniz rule for the derivative of order `q` of a bilinear expression `B(f, g)` of two smooth
functions of time is proved by induction on `q` with Pascal's rule for the binomial
coefficients. The derivatives are taken within a set in which derivatives are unique, such as a
closed interval, so the rule holds at the end points of the time slab.

For the second rule let `A(t, x)` be the label of the particle that is at `x` at the time `t`.
The field of a profile is `f♮(t, x) = f(t, A(t, x), k·A(t, x))`. The label of a particle does not
change along its trajectory, so `∂ₜA + (U·∇)A = 0`. By the chain rule the derivative of `f♮` in the
direction `(1, U)` of space-time is the derivative of `f` in the direction `(1, 0, 0)` of the
variables `(t, a, s)`: only the time derivative of the profile at a fixed label and a fixed phase
remains.

## Main results

* **lemma** `TorusEuler.iteratedDerivWithin_bilinear`: for a continuous bilinear map `B`, a set
  `S` of real numbers with unique derivatives, `t ∈ S`, and `f`, `g` smooth on `S`: the derivative
  of order `q` of `r ↦ B (f r) (g r)` within `S` at `t` is
  `∑_{i ≤ q} C(q, i) B(f^(i)(t), g^(q-i)(t))`.
* **definition** `TorusEuler.HierarchySmoothProfile.slabTimePartial`: the linear operator that
  sends a smooth profile `f(t, a, s)` on `[0, T]` to its time derivative at a fixed label and a
  fixed phase.
* **all** `TorusEuler.HierarchySmoothProfile.slabTimePartial_graphRead`: for every velocity `U`
  that is smooth on `[0, T] × ℝ³` and periodic, with its label flow `X`, every smooth profile `f`
  and every covector `k`, at every time `t` of `[0, T]` and every point `x`:
  `∂ₜ(f♮)(t, x) + D(f♮)(t, x) U(t, x) = (∂ₜf)♮(t, x)`, with the time derivative of `f♮` taken at
  the fixed point `x` within `[0, T]`.

## Relations

The field of a profile is `TorusEuler.HierarchySmoothProfile.graphRead` and the derivative of
the label map in time and space is
`TorusEuler.IsLabelFlowOn.hasFDerivWithinAt_inverseLabel_time_label`
(`Euler.Torus.Hierarchy.PhysicalGraph`). The label flow is `TorusEuler.IsLabelFlowOn`
(`Euler.Torus.Flow.TorusLabelFlow`), and the smoothness of the label map is
`TorusEuler.IsLabelFlowOn.contDiffOn_inverseLabelFlow`
(`Euler.Torus.Amplification.LocalizedSeedRegularity`).

`iteratedDerivWithin_bilinear` is used throughout the folder: for the products of coefficients
(`Euler.Torus.Terminal.CoefficientTimeProduct`), for the advection term
(`Euler.Torus.Terminal.TimeAdvection`), for the residual of a truncated field
(`Euler.Torus.Terminal.TimeCutoffResidual`), for the leading profile
(`Euler.Torus.Terminal.LeadingTime`) and in `Euler.Torus.Terminal.TimeGraphBounds`.
`slabTimePartial_graphRead` is the first order of the recurrence
`TorusEuler.HierarchyTwistedProfile.eulerianTimeJet_graphRead_succ`
(`Euler.Torus.Terminal.TimeGraphBounds`).

## What stays open

The module contains identities only. The second rule is proved for one time derivative; its
iteration, with the bounds, is in `Euler.Torus.Terminal.TimeGraphBounds`.
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "TimeSlab(" T ")" => Icc (0 : ℝ) T
local notation "SpaceTimeSlab(" T ")" => Set.prod (TimeSlab(T)) (univ : Set Vec3)

/-- The one-dimensional Leibniz rule for a continuous bilinear operation.

Let `B` be a continuous bilinear map between real normed spaces, `S` a set of real numbers in
which derivatives are unique, `t` a point of `S`, and `f`, `g` functions that are smooth on `S`.
Then for every `q` the derivative of order `q` of `r ↦ B (f r) (g r)` within `S` at `t` is the sum
over `i ≤ q` of the binomial coefficient `C(q, i)` times `B` applied to the derivative of order
`i` of `f` and the derivative of order `q - i` of `g`, both within `S` at `t`.

Every time derivative of a product in the folder is expanded with this rule, on a closed time
interval and at its end points. The proof is an induction on `q`: the derivative of the product
is a sum of two products, the induction hypothesis applies to each, and Pascal's rule combines
the two sums. -/
theorem iteratedDerivWithin_bilinear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → E} {g : ℝ → F} {S : Set ℝ} {t : ℝ} (hS : UniqueDiffOn ℝ S) (ht : t ∈ S)
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) (q : ℕ) :
    iteratedDerivWithin q (fun r => B (f r) (g r)) S t = ∑ i ∈ Finset.range (q + 1),
      q.choose i • B (iteratedDerivWithin i f S t) (iteratedDerivWithin (q - i) g S t) := by
  induction q generalizing f g with
  | zero => simp
  | succ q ih =>
    have hf' := hf.derivWithin hS (m := ∞) (by simp)
    have hg' := hg.derivWithin hS (m := ∞) (by simp)
    have hderiv (r : ℝ) (hr : r ∈ S) :
        derivWithin (fun y => B (f y) (g y)) S r =
          B (f r) (derivWithin g S r) + B (derivWithin f S r) (g r) :=
      B.derivWithin_of_bilinear (hf.differentiableOn (by simp) r hr) (hg.differentiableOn (by simp) r hr)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (fun r hr => hderiv r hr) ht]
    have hleft : ContDiffWithinAt ℝ q (fun r => B (f r) (derivWithin g S r)) S t :=
      ((B.contDiff.comp_contDiffOn hf).clm_apply hg').of_le (by simp) t ht
    have hright : ContDiffWithinAt ℝ q (fun r => B (derivWithin f S r) (g r)) S t :=
      ((B.contDiff.comp_contDiffOn hf').clm_apply hg).of_le (by simp) t ht
    change iteratedDerivWithin q ((fun r => B (f r) (derivWithin g S r)) +
      (fun r => B (derivWithin f S r) (g r))) S t = _
    rw [iteratedDerivWithin_add ht hS hleft hright, ih hf hg', ih hf' hg]
    simp only [← iteratedDerivWithin_succ']
    nth_rw 1 [Finset.sum_range_succ']
    nth_rw 2 [Finset.sum_range_succ']
    simp only [Nat.choose_succ_succ', add_smul, Finset.sum_add_distrib,
      Nat.choose_zero_right, one_nsmul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    nth_rw 3 [Finset.sum_range_succ]
    have hs (j : ℕ) (hj : j ∈ Finset.range q) : q - (j + 1) + 1 = q - j := by
      have := Finset.mem_range.mp hj
      omega
    simp +contextual [hs]
    abel

namespace HierarchySmoothProfile

variable {T : ℝ}

/-- At fixed label and phase this is the ordinary time derivative on the slab. It is the linear
operator on the smooth profiles `f(t, a, s)` on `[0, T]` that differentiates in the direction
`(1, 0, 0)`: in the time, with the label `a` and the phase `s` held fixed. The second chain rule
of (3.1) of the paper is stated with it. -/
def slabTimePartial (hT : 0 < T) :
    HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T E :=
  derivativeAlong hT (constant (1,0,0))

/-- At a point of the slab, the value of `slabTimePartial hT f` is the derivative of the profile
`f` within the slab in the direction `(1, 0, 0)` of the variables `(t, a, s)`. -/
theorem slabTimePartial_apply (hT : 0 < T) (f : HierarchySmoothProfile T E)
    {z : HierarchyProfilePoint} (hz : z ∈ hierarchyProfileSlab T) :
    (slabTimePartial hT f).val z = fderivWithin ℝ f.val (hierarchyProfileSlab T) z (1,0,0) := by
  rw [slabTimePartial, derivativeAlong_apply _ _ _ hz, constant_apply _ hz]

/-- Inverse-flow graph evaluation transforms the time derivative at fixed
label and phase to the Eulerian material derivative.

Let `U` be a velocity that is smooth on `[0, T] × ℝ³`, `T > 0`, and periodic at every time of
`[0, T]`, let `X` be its label flow, and let `A t` be the map that sends a point to the label of
the particle which is there at the time `t`. For a smooth profile `f` and a covector `k` write
`f♮` for the field `(t, x) ↦ f(t, A t x, k·A t x)`. Then at every time `t` of `[0, T]` and every
point `x`, the time derivative of `f♮` at the fixed point `x`, taken within `[0, T]`, plus the
spatial derivative of `f♮` at `x` applied to `U t x`, equals the field of the profile
`slabTimePartial hT f` at `(t, x)`.

This is the second chain rule of (3.1) of the paper, `(∂ₜ + U·∇)(f♮) = (∂ₜf)♮`, on the closed time
slab. The recurrence for the Eulerian time derivatives of the fields of a step starts from it.
The proof differentiates the composition of `f` with the map `(t, x) ↦ (t, A t x, k·A t x)` and
uses that the derivative of `A` in the direction `(1, U)` vanishes. -/
theorem slabTimePartial_graphRead (hT : 0 < T) (f : HierarchySmoothProfile T E)
    {U : Velocity} {X : ℝ → Velocity} (hX : IsLabelFlowOn U X TimeSlab(T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) SpaceTimeSlab(T))
    (hper : ∀ r ∈ TimeSlab(T), SpatiallyPeriodic (U r))
    (k : Vec3) {t : ℝ} (ht : t ∈ TimeSlab(T)) (x : Vec3) :
    let A : Velocity := fun r => X r 0
    derivWithin (fun r => graphRead A k f r x) TimeSlab(T) t +
        fderiv ℝ (graphRead A k f t) x (U t x) =
      graphRead A k (slabTimePartial hT f) t x := by
  let A : Velocity := fun r => X r 0
  let G : ℝ × Vec3 → HierarchyProfilePoint := fun z => hierarchyGraphPoint A k z.1 z.2
  let z := G (t,x)
  let DA := fderiv ℝ (A t) x
  let D := ((toSpanSingleton ℝ (-(DA (U t x)))).coprod DA)
  let DF := fderivWithin ℝ f.val (hierarchyProfileSlab T) z
  have hz : z ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have hAreg := hX.contDiffOn_inverseLabelFlow hT hU hper
  -- the derivative of the label map in time and space is `(τ, v) ↦ DA (v - τ U)`
  have hA : HasFDerivWithinAt (Function.uncurry A) D SpaceTimeSlab(T) (t,x) :=
    hX.hasFDerivWithinAt_inverseLabel_time_label hT hU hper hAreg ht x
  have hfst : HasFDerivWithinAt Prod.fst (fst ℝ ℝ Vec3) SpaceTimeSlab(T) (t,x) :=
    hasFDerivWithinAt_fst
  have hG' : HasFDerivWithinAt G
      ((fst ℝ ℝ Vec3).prod (D.prod ((innerSL ℝ k).comp D)))
      SpaceTimeSlab(T) (t,x) := hfst.prodMk
    (hA.prodMk ((innerSL ℝ k).hasFDerivAt.comp_hasFDerivWithinAt (t,x) hA))
  have hDF : HasFDerivWithinAt f.val DF (hierarchyProfileSlab T) z :=
    ((smooth f).differentiableOn (by simp) z hz).hasFDerivWithinAt
  let DG := (fst ℝ ℝ Vec3).prod (D.prod ((innerSL ℝ k).comp D))
  -- the chain rule for the profile composed with the graph map, then its time and space parts
  have hRead : HasFDerivWithinAt (Function.uncurry (graphRead A k f))
      (DF.comp DG) SpaceTimeSlab(T) (t,x) :=
    hDF.comp (t,x) hG' (fun r hr => show G r ∈ hierarchyProfileSlab T from ⟨hr.1, mem_univ _⟩)
  have htimeRaw := hRead.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t TimeSlab(T)).prodMk (hasDerivWithinAt_const t TimeSlab(T) x))
    (fun r hr => show (r,x) ∈ SpaceTimeSlab(T) from ⟨hr,mem_univ x⟩)
  have htime : HasDerivWithinAt (fun r => graphRead A k f r x) ((DF.comp DG) (1,0)) TimeSlab(T) t :=
    htimeRaw
  have hspace : HasFDerivAt (graphRead A k f t) ((DF.comp DG).comp (inr ℝ ℝ Vec3)) x :=
    hRead.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    (Eventually.of_forall fun y => ⟨ht, mem_univ y⟩)
  change derivWithin (fun r => graphRead A k f r x) TimeSlab(T) t +
    fderiv ℝ (graphRead A k f t) x (U t x) = (slabTimePartial hT f).val z
  rw [htime.derivWithin (uniqueDiffOn_Icc hT t ht), hspace.fderiv, slabTimePartial_apply hT f hz]
  -- the direction `(1, U)` goes to `(1, 0, 0)`, because the label is constant along the flow
  change DF (DG (1,0)) + DF (DG (0,U t x)) = DF (1,0,0)
  rw [← map_add, ← map_add]
  change DF (DG ((1,0) + (0,U t x))) = DF (1,0,0)
  congr 1
  simp only [DG, ContinuousLinearMap.prod_apply, Prod.fst_add, Prod.snd_add, add_zero, zero_add,
    comp_apply, D, coprod_apply, toSpanSingleton_apply, one_smul, neg_add_cancel, map_zero]
  change ((1 : ℝ) + 0, (0 : Vec3), (0 : ℝ)) = (1, 0, 0)
  rw [add_zero]

end HierarchySmoothProfile

end

end TorusEuler
