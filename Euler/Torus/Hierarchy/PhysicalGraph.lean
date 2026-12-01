/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyPhysicalGraph.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.LabelFlowGeometry
public import Euler.Torus.Hierarchy.ConcreteCompletion
public import Euler.Torus.Hierarchy.ConcreteTransverse
public import Euler.Torus.Hierarchy.FiniteHierarchyConstruction
public import Euler.Torus.Hierarchy.PhysicalHierarchyResidual
public import Euler.Torus.Hierarchy.TwistedCompletion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reading a profile in the position: the Euler residual and the divergence on the phase graph

A profile `f(t, a, s)` gives the field `f♮(t, x) = f(t, A(t, x), k·A(t, x))`, with `A` the inverse
flow of the parent. By `TorusEuler.HierarchyTwistedProfile.momentumResidual_construct_graphRead`,
for the profiles `W`, `Q` of the recursion of depth `P ≥ 2` over the parent, the Euler residual of
`(U + W♮, p + Q♮)` is the reading of the remainder plus the two switch terms. It assumes `U` smooth
and periodic, `A` smooth, and holds where `p` is differentiable.
`Euler.Torus.Hierarchy.PhysicalApproximation` uses it for the equation of the approximate solution.

## Motivation

A profile `f(t, a, s)` of the expansion gives the field `f♮(t, x) = f(t, A(t, x), k·A(t, x))`
in the position, where `A` is the inverse flow of the parent and `k·a` the phase of the label
`a`. What are the Euler residual and the divergence of the sum of the parent and such a field?
This module proves that they are the operators of the expansion applied to the profile, read
on the same graph. It is the step in the proof of Lemma 5.8 of the paper (Section 5.6) that
turns the identity (5.29) between profiles into the equation (5.46) in the position, and
`d̃·W = 0` into `div V = 0`. It also shows that the field is periodic and has the parity of
the profile.

## The idea

The inverse flow satisfies `∂ₜA + (DₓA) U = 0`: labels are carried by the parent. With the two
chain rules of (3.1), the derivative of `f♮` along the parent is `(∂ₜf)♮`, and its gradient is
`(d̃ f)♮` with `d̃ = d + κ ∂ₛ`, where `d = (DₓA)ᵀ∇ₐ` and `κ = (DₓA)ᵀk`. Inserting these into
`∂ₜ(U + W♮) + ((U + W♮)·∇)(U + W♮) + ∇(p + q♮)` gives the residual of the parent plus
`((∂ₜ + M) W + (W·d) W + (W·κ) ∂ₛW + d q + κ ∂ₛq)♮`, with `M = ∇U` at the position. All time
derivatives are taken within the closed time interval of the parent. For the profiles of the
recursion the expression in parentheses plus the residual of the parent in the labels is the
remainder plus the two switch terms, and the residual of the parent, read back on the graph,
is itself. In the same way `div f♮ = (d̃·f)♮`. The total divergence of an oscillation with its
divergence correction vanishes, because their sum is a curl in the variables of the graph.
Periodicity of `f♮` follows from `A(t, x + n) = A(t, x) + n` and the invariance of the profile
under the shifts `(a, s) ↦ (a + n, s + k·n)`, and oddness from the oddness of `A` and the
parity of the profile under `(a, s) ↦ (-a, -s)`.

## Main results

* **definition** `TorusEuler.HierarchySmoothProfile.graphRead`: the field `f♮` of a smooth
  profile. `TorusEuler.HierarchyTwistedProfile.graphRead` is the same for a profile of the
  expansion, and `TorusEuler.hierarchyGraphPoint` is the point `(t, A(t, x), k·A(t, x))`.
* **all** `TorusEuler.IsLabelFlowOn.hasFDerivWithinAt_inverseLabel_time_label`: for the flow on
  `[0, T]`, `T > 0`, of a smooth periodic velocity `U` whose inverse flow `A(t, x)` is smooth
  on `[0, T] × ℝ³`, the derivative of `A` within this slab is `-DₓA(t, x) U(t, x)` in time and
  `DₓA(t, x)` in space.
* **lemma** `TorusEuler.HierarchySmoothProfile.momentumResidual_graphRead`: at a point `(t, x)`
  where `A` has such a derivative, the coefficient profiles have the values `DₓA`, `∇U` and
  `(DₓA)ᵀk` on the graph, and `U` and `p` are differentiable, the Euler residual of
  `(U + W♮, p + q♮)` is the residual of `(U, p)` plus
  `((∂ₜ + M) W + (W·d) W + (W·κ) ∂ₛW + d q + κ ∂ₛq)♮`.
* **all** `TorusEuler.HierarchyTwistedProfile.momentumResidual_construct_graphRead`: for the
  flow of a smooth periodic parent with a smooth inverse flow, coefficient profiles with the
  values of the parent, any solvers over them, a leading wave, and a residual profile with the
  values `R(t, X(t, a))` of the residual of `(U, p)`, the recursion of depth `P ≥ 2` gives `W`
  and `Q` such that the Euler residual of `(U + W♮, p + Q♮)` is the reading of the remainder
  plus the two switch terms, at every point where `p` is differentiable.
* **definition** `TorusEuler.HierarchySmoothProfile.profileTotalDivergence`: the divergence
  `d̃·W` of a vector profile, the sum of its label part and its phase part.
* **lemma** `TorusEuler.HierarchySmoothProfile.divergence_transportedSmoothProfile`: at a point
  where `A(t, ·)` is differentiable and the coefficients have the values of the graph,
  `div W♮ = (d̃·W)♮`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.profileTotalDivergence_completedOutput_eq_zero`:
  for every transverse output `V` of the operators, the total divergence of `V` plus its
  divergence correction is zero, when the wave vector does not depend on the phase and does not
  vanish, and the coefficients have the values of the graph of a map `A` that is `C²` and onto
  at each time.
* **all** `TorusEuler.HierarchyTwistedProfile.spatiallyPeriodic_inverseParentGraphRead` and
  `TorusEuler.HierarchyTwistedProfile.inverseParentGraphRead_reflection`: for the flow of a
  smooth periodic parent, `f♮` is periodic for every profile of the expansion, and for an odd
  parent `f♮(t, -x) = sign · f♮(t, x)` when `f(t, -a, -s) = sign · f(t, a, s)`.

## Relations

The pointwise identities for a general graph are
`TorusEuler.momentumResidual_transportedHierarchy` and
`TorusEuler.divergence_transportedHierarchy` (`Euler.Torus.Hierarchy.PhysicalHierarchyResidual`),
and the field `f♮` is `TorusEuler.transportedProfile` (`Euler.Torus.Flow.TransportedPhase`). This
module evaluates them with the operators
`TorusEuler.HierarchySmoothProfile.hierarchyConcreteOperators`
(`Euler.Torus.Hierarchy.ConcreteOperators`). The identity between profiles is
`TorusEuler.FiniteHierarchySolvers.construct_momentum`
(`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`), and the curl structure of the divergence
correction is `TorusEuler.HierarchySmoothProfile.profileCompletion_slowFastDivergence`
(`Euler.Torus.Hierarchy.ConcreteCompletion`).

`Euler.Torus.Hierarchy.PhysicalApproximation` combines the results of this module into the
properties of the approximate solution of a step. `Euler.Torus.Hierarchy.PhysicalPiola` proves
that the means are divergence free in the sense of `profileTotalDivergence`, and
`Euler.Torus.Hierarchy.PhysicalPressureBounds` uses the residual identity for the pressures.
`transverse_of_phaseAdv_eq_zero`, which recovers `κ·V = 0` from the vanishing of the phase
advection by `V`, is used in `Euler.Torus.Hierarchy.TwistedSourceCancellation`. The folder
`Terminal` differentiates `graphRead` in time (`Euler.Torus.Terminal.TimeGraphCalculus`).

## What stays open

The module proves identities only, no bound. The flow of the parent, the values of the
coefficient profiles and the solvers are hypotheses, supplied by
`Euler.Torus.Hierarchy.ParentGeometry` and `Euler.Torus.Hierarchy.PhysicalSolvers`. The
derivatives of `f♮` in the position are estimated in `Euler.Torus.Hierarchy.PhaseJetBounds` and
`Euler.Torus.Hierarchy.GraphNorms`.
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

noncomputable section

/-- The point where a profile is read at an Eulerian space-time point. -/
def hierarchyGraphPoint (A : Velocity) (k : Vec3) (t : ℝ) (x : Vec3) :
    HierarchyProfilePoint :=
  (t, A t x, ⟪k, A t x⟫_ℝ)

namespace HierarchySmoothProfile

variable {T : ℝ}

/-- Read the actual smooth profile on the transported graph: for a map `A` from positions to
labels and a constant vector `k`, `graphRead A k f t x = f(t, A t x, k·A t x)`. With `A` the
inverse flow of the parent this is the field `f♮` of Section 3.1 of the paper, the profile
evaluated at the label and at the phase of the particle at `x`. The velocity, the pressure and
the residual of a step are fields of this form. -/
def graphRead {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Velocity) (k : Vec3) (f : HierarchySmoothProfile T E) : ℝ → Vec3 → E :=
  transportedProfile A k (fun t a s => f.val (t, a, s))

/-- Graph evaluation preserves the full joint smoothness within the slab. -/
theorem contDiffOn_graphRead {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Velocity} (k : Vec3) (f : HierarchySmoothProfile T E)
    (hA : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ (univ : Set Vec3))) :
    ContDiffOn ℝ ∞ (Function.uncurry (graphRead A k f))
      (Icc 0 T ×ˢ (univ : Set Vec3)) :=
  (smooth f).comp (contDiffOn_fst.prodMk (hA.prodMk ((innerSL ℝ k).contDiff.comp_contDiffOn hA)))
    (fun _ hz => ⟨hz.1, mem_univ _⟩)

end HierarchySmoothProfile

private def graphLabelInclusion : Vec3 →L[ℝ] HierarchyProfilePoint :=
  (inr ℝ ℝ (Vec3 × ℝ)).comp (inl ℝ Vec3 ℝ)

private theorem graphProfileDerivative_split {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : HierarchyProfilePoint →L[ℝ] E) :
    D = (toSpanSingleton ℝ (D (1, 0, 0))).coprod
      ((D.comp graphLabelInclusion).coprod (toSpanSingleton ℝ (D (0, 0, 1)))) := by
  apply ContinuousLinearMap.ext
  rintro ⟨t, a, s⟩
  change D (t, a, s) = t • D (1, 0, 0) + (D (0, a, 0) + s • D (0, 0, 1))
  rw [← map_smul, ← map_smul, ← map_add, ← map_add]
  simp

private theorem graphTimeLabelDerivative_split (D : (ℝ × Vec3) →L[ℝ] Vec3) :
    D = (toSpanSingleton ℝ (D (1, 0))).coprod (D.comp (inr ℝ ℝ Vec3)) := by
  apply ContinuousLinearMap.ext
  rintro ⟨t, a⟩
  change D (t, a) = t • D (1, 0) + D (0, a)
  rw [← map_smul, ← map_add]
  simp

/-- The joint derivative of the actual inverse parent flow has the
inverse-label time component and its exact spatial coframe. Statement: let `X` be the flow on
`[0, T]`, `T > 0`, of a velocity `U` that is smooth on `[0, T] × ℝ³` and periodic, and let the
inverse flow `A(t, x) = X t 0 x`, the label of the particle that is at `x` at the time `t`, be
smooth on `[0, T] × ℝ³`. Then at every `t ∈ [0, T]` and `x` the derivative of `A` within the
slab is `-DₓA(t, x) U(t, x)` in the time direction and `DₓA(t, x)` in the space directions.
So `∂ₜA + (U·∇)A = 0`: the label is constant along the particle paths. This is what turns
the time derivative of a profile at fixed label into the derivative along the parent of the
field in the position, the second chain rule of (3.1). The proof splits the derivative of `A`
into its two parts and identifies the time part with the derivative of the inverse label
along the flow. -/
theorem IsLabelFlowOn.hasFDerivWithinAt_inverseLabel_time_label
    {U : Velocity} {X : ℝ → Velocity} {T t : ℝ} (hX : IsLabelFlowOn U X (Icc 0 T))
    (hT : 0 < T) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hAreg : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => X z.1 0 z.2)
      (Icc 0 T ×ˢ (univ : Set Vec3)))
    (ht : t ∈ Icc 0 T) (x : Vec3) :
    let A : Velocity := fun r => X r 0
    let Ax := fderiv ℝ (A t) x
    HasFDerivWithinAt (Function.uncurry A) ((toSpanSingleton ℝ (-(Ax (U t x)))).coprod Ax)
      (Icc 0 T ×ˢ univ) (t, x) := by
  let A : Velocity := fun r => X r 0
  let S : Set (ℝ × Vec3) := Icc 0 T ×ˢ univ
  let D := fderivWithin ℝ (Function.uncurry A) S (t, x)
  let Ax := fderiv ℝ (A t) x
  have hA : ContDiffOn ℝ ∞ (Function.uncurry A) S := hAreg
  have hd : HasFDerivWithinAt (Function.uncurry A) D S (t, x) :=
    ((hA.differentiableOn (by simp)) _ ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hsp := hd.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    (Eventually.of_forall fun y => show (t, y) ∈ S from ⟨ht, mem_univ _⟩)
  have hsp' : D.comp (inr ℝ ℝ Vec3) = Ax := hsp.fderiv.symm
  have hdtime := hd.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) x))
    (fun r hr => show (r, x) ∈ S from ⟨hr, mem_univ _⟩)
  have hTime : HasDerivWithinAt (fun r => A r x) (D (1, 0)) (Icc 0 T) t := hdtime
  have hI : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  have hTime' := hX.hasDerivWithinAt_inverseLabel hT (hU.of_le (by simp)) hper
    (left_mem_Icc.mpr hT.le) ht x
  have hdt : D (1, 0) = -(Ax (U t x)) :=
    (hTime.derivWithin hI).symm.trans (hTime'.derivWithin hI)
  rw [graphTimeLabelDerivative_split D, hsp', hdt] at hd
  exact hd

namespace HierarchySmoothProfile

variable {T : ℝ}

local notation "VP" => HierarchySmoothProfile T Vec3
local notation "SP" => HierarchySmoothProfile T ℝ
local notation "VPmap" => HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)

private theorem labelGradient_graphEval (hT : 0 < T) (G : VPmap) (q : SP)
    {z : HierarchyProfilePoint} (hz : z ∈ hierarchyProfileSlab T) {qa : Vec3}
    (ha : ∀ v, fderivWithin ℝ q.val (hierarchyProfileSlab T) z (0, v, 0) = ⟪qa, v⟫_ℝ) :
    (labelGradient hT G q).val z = (G.val z).adjoint qa := by
  rw [labelGradient_apply hT G q hz]
  change (∑ i : Fin 3, fderivWithin ℝ q.val (hierarchyProfileSlab T) z
    (0, G.val z (EuclideanSpace.single i 1), 0) • EuclideanSpace.single i 1) = _
  simp only [ha, ← adjoint_inner_left, EuclideanSpace.inner_single_right, one_mul]
  exact sum_coordinateDirection _

set_option maxHeartbeats 950000 in
/-- The actual Eulerian momentum equals the physical parent residual
plus the concrete profile momentum read on the transported phase graph.
Statement: let `t ∈ [0, T]`, and let `A` have at `(t, x)`, within the slab, the derivative `At`
in time and `Ax` in space, with `At + Ax (U t x) = 0`. Let `U` be differentiable in time and in
space at `(t, x)` and `p t` differentiable at `x`, and let the coefficient profiles have, at
the point of the graph over `(t, x)`, the values `G = Ax`, `M = ∇U(t, x)` and `κ = Axᵀ k`. Then
for every vector profile `W` and scalar profile `q`, the Euler residual of
`(U + W♮, p + q♮)` at `(t, x)`, with the time derivative within `[0, T]`, is the residual of
`(U, p)` plus the reading on the graph of
`(∂ₜ + M) W + (W·d) W + (W·κ) ∂ₛW + d q + κ ∂ₛq`.
This is the computation in the proof of Lemma 5.8 that turns the identity (5.29) between
profiles into the equation (5.46). The proof evaluates the six operators at the point of the
graph and applies `momentumResidual_transportedHierarchy`. -/
theorem momentumResidual_graphRead (hT : 0 < T) (G M : VPmap) (κ W : VP) (q : SP)
    {U A : Velocity} {p : Pressure} {t : ℝ} {x k At : Vec3} {Ax : Vec3 →L[ℝ] Vec3}
    (ht : t ∈ Icc 0 T)
    (hA : HasFDerivWithinAt (Function.uncurry A) ((toSpanSingleton ℝ At).coprod Ax)
      (Icc 0 T ×ˢ univ) (t, x))
    (htransport : At + Ax (U t x) = 0)
    (hUt : DifferentiableWithinAt ℝ (fun r => U r x) (Icc 0 T) t)
    (hUx : DifferentiableAt ℝ (U t) x) (hp : DifferentiableAt ℝ (p t) x)
    (hG : G.val (hierarchyGraphPoint A k t x) = Ax)
    (hM : M.val (hierarchyGraphPoint A k t x) = fderiv ℝ (U t) x)
    (hκ : κ.val (hierarchyGraphPoint A k t x) = Ax.adjoint k) :
    let O := hierarchyConcreteOperators hT G M κ
    momentumResidual (Icc 0 T) (U + graphRead A k W) (p + graphRead A k q) t x =
      graphRead A k (O.material W + O.labelAdv W W + O.phaseAdv W W +
        O.labelGrad q + O.phaseGrad q) t x + momentumResidual (Icc 0 T) U p t x := by
  let z := hierarchyGraphPoint A k t x
  let O := hierarchyConcreteOperators hT G M κ
  have hz : z ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  -- the derivatives of `W` and `q` at the point of the graph, split into time, label and phase
  let DW := fderivWithin ℝ W.val (hierarchyProfileSlab T) z
  let Dq := fderivWithin ℝ q.val (hierarchyProfileSlab T) z
  let wt := DW (1, 0, 0)
  let ws := DW (0, 0, 1)
  let wa := DW.comp graphLabelInclusion
  let qs := Dq (0, 0, 1)
  let qa := (InnerProductSpace.toDual ℝ Vec3).symm (Dq.comp graphLabelInclusion)
  have hqa : innerSL ℝ qa = Dq.comp graphLabelInclusion :=
    (InnerProductSpace.toDual ℝ Vec3).apply_symm_apply _
  have hW : HasFDerivWithinAt W.val DW (hierarchyProfileSlab T) z :=
    ((smooth W).differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hWp : HasFDerivWithinAt W.val
      ((toSpanSingleton ℝ wt).coprod (wa.coprod (toSpanSingleton ℝ ws)))
      (hierarchyProfileSlab T) z :=
    graphProfileDerivative_split DW ▸ hW
  have hqD : HasFDerivWithinAt q.val Dq (hierarchyProfileSlab T) z :=
    ((smooth q).differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hq' := hqD.comp_hasFDerivAt z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z.2)
    (Eventually.of_forall fun y : Vec3 × ℝ =>
      show (t, y) ∈ hierarchyProfileSlab T from ⟨ht, mem_univ _⟩)
  have hdq : Dq.comp (inr ℝ ℝ (Vec3 × ℝ)) =
      (innerSL ℝ qa).coprod (toSpanSingleton ℝ qs) := by
    rw [hqa]
    apply ContinuousLinearMap.ext
    rintro ⟨a, s⟩
    change Dq (0, a, s) = Dq (0, a, 0) + s • Dq (0, 0, 1)
    rw [← map_smul, ← map_add]
    simp
  rw [hdq] at hq'
  -- the values at the point of the graph of the five terms of the profile momentum
  have hMat : (O.material W).val z = wt + (fderiv ℝ (U t) x) (W.val z) := by
    rw [hierarchyConcreteOperators_material_apply hT G M κ W hz, hM]
  have hSlow : (O.labelAdv W W).val z = wa (Ax (W.val z)) := by
    change (advect hT (labelDirections G) W W).val z = _
    rw [advect_apply hT _ W W hz, labelDirections_apply G W hz, hG]
    rfl
  have hFast : (O.phaseAdv W W).val z = ⟪Ax.adjoint k, W.val z⟫_ℝ • ws := by
    change (advect hT (phaseDirections κ) W W).val z = _
    rw [advect_apply hT _ W W hz, phaseDirections_apply κ W hz, hκ]
    change DW (0, 0, ⟪Ax.adjoint k, W.val z⟫_ℝ) = _
    rw [← map_smul]
    simp
  have hSlowQ : (O.labelGrad q).val z = Ax.adjoint qa := by
    change (labelGradient hT G q).val z = _
    rw [labelGradient_graphEval hT G q hz (fun v => by
      change Dq (0, v, 0) = (innerSL ℝ qa) v
      rw [hqa]
      rfl), hG]
  have hFastQ : (O.phaseGrad q).val z = qs • Ax.adjoint k := by
    change (phaseGradient hT κ q).val z = _
    rw [phaseGradient_apply hT κ q hz, hκ]
  have hI : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  -- the residual of the sum, by the chain rules on the graph
  change momentumResidual (Icc 0 T) (U + graphRead A k W) (p + graphRead A k q) t x =
    (O.material W + O.labelAdv W W + O.phaseAdv W W + O.labelGrad q + O.phaseGrad q).val z +
      momentumResidual (Icc 0 T) U p t x
  rw [graphRead, graphRead, momentumResidual_transportedHierarchy (p := p) ht hI hA htransport
    hUt.hasDerivWithinAt hUx hp hWp hq']
  simp only [Submodule.coe_add, Pi.add_apply, hMat, hSlow, hFast, hSlowQ, hFastQ,
    transportedProfile, add_apply, comp_apply, smulRight_apply, innerSL_apply_apply]
  dsimp only [z, hierarchyGraphPoint]
  abel

/-- The same momentum identity with the actual inverse parent
trajectory, coframe, strain and transported covector. -/
theorem momentumResidual_graphRead_parent
    {U : Velocity} {X : ℝ → Velocity} {p : Pressure} (hT : 0 < T)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ r ∈ Icc 0 T, SpatiallyPeriodic (U r))
    (hAreg : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => X z.1 0 z.2)
      (Icc 0 T ×ˢ (univ : Set Vec3)))
    (G M : VPmap) (κ W : VP) (q : SP) (k : Vec3)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) (hp : DifferentiableAt ℝ (p t) x)
    (hG : ∀ a s, G.val (t, a, s) = fderiv ℝ (X t 0) (X 0 t a))
    (hM : ∀ a s, M.val (t, a, s) = fderiv ℝ (U t) (X 0 t a))
    (hκ : ∀ a s, κ.val (t, a, s) = labelWaveVector X 0 a k t) :
    let A : Velocity := fun r => X r 0
    let O := hierarchyConcreteOperators hT G M κ
    momentumResidual (Icc 0 T) (U + graphRead A k W) (p + graphRead A k q) t x =
      graphRead A k (O.material W + O.labelAdv W W + O.phaseAdv W W +
        O.labelGrad q + O.phaseGrad q) t x + momentumResidual (Icc 0 T) U p t x := by
  let A : Velocity := fun r => X r 0
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  have hInv : X 0 t (A t x) = x := ((hX.inverse hLip (left_mem_Icc.mpr hT.le) ht).2 x)
  let D := Icc 0 T ×ˢ (univ : Set Vec3)
  have hUd : HasFDerivWithinAt (Function.uncurry U)
      (fderivWithin ℝ (Function.uncurry U) D (t, x)) D (t, x) :=
    ((hU.differentiableOn (by simp)) (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hTime : DifferentiableWithinAt ℝ (fun r => U r x) (Icc 0 T) t := by
    have hTime' := hUd.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) x))
      (fun r hr => show (r, x) ∈ D from ⟨hr, mem_univ x⟩)
    exact hTime'.differentiableWithinAt
  have hSpace : DifferentiableAt ℝ (U t) x :=
    (hUd.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
      (Eventually.of_forall fun y => mem_prod.mpr ⟨ht, mem_univ y⟩)).differentiableAt
  apply momentumResidual_graphRead hT G M κ W q ht
    (hX.hasFDerivWithinAt_inverseLabel_time_label hT hU hper hAreg ht x)
    (neg_add_cancel _) hTime hSpace hp
  · change G.val (t, A t x, ⟪k, A t x⟫_ℝ) = _
    rw [hG, hInv]
  · change M.val (t, A t x, ⟪k, A t x⟫_ℝ) = _
    rw [hM, hInv]
  · change κ.val (t, A t x, ⟪k, A t x⟫_ℝ) = _
    rw [hκ, labelWaveVector, hInv]

end HierarchySmoothProfile

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "VPmap" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

set_option maxHeartbeats 1300000 in
/-- The constructed skew-periodic hierarchy has exactly the retained
remainder and activation switches in Eulerian momentum. The physical
parent residual is the phase-independent profile pulled back by the
forward parent flow.
Statement: let `X` be the flow on `[0, T]`, `T > 0`, of a velocity `U` that is smooth on
`[0, T] × ℝ³` and periodic, with a smooth inverse flow. Let `G`, `M`, `κ` be profiles with
the values `(DₐX)⁻¹`, `∇U` along the flow and `(DₐX)⁻ᵀk` at the time `t`, let `S` be
solvers for the operators over them, and let the leading wave satisfy
`(∂ₜ + M) V₁ + κ ∂ₛp₁ = leadingSwitch`. Let the profile `parentResidual` equal its own phase
average and have the values `R(t, X(t, a))` of the residual `R` of `(U, p)` at the time `t`.
Then for the profiles `u` of the recursion of depth `P ≥ 2`, with total velocity `W` and total
pressure `Q`, at every `x` where `p t` is differentiable,
`∂ₜV + (V·∇)V + ∇Π = (R_P + leadingSwitch + completionSwitch)♮` for `V = U + W♮` and
`Π = p + Q♮`. This is equation (5.46) of Lemma 5.8: the residual of the parent is cancelled,
and the remainder of the expansion and the two terms of the switch are left. The proof reads
the identity `FiniteHierarchySolvers.construct_momentum` between profiles on the graph by
`momentumResidual_graphRead_parent`, and uses that the residual profile read on the graph is
the residual of the parent. -/
theorem momentumResidual_construct_graphRead
    {U : Velocity} {X : ℝ → Velocity} {p : Pressure} (hT : 0 < T)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ r ∈ Icc 0 T, SpatiallyPeriodic (U r))
    (hAreg : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => X z.1 0 z.2)
      (Icc 0 T ×ˢ (univ : Set Vec3)))
    (G M : VPmap) (κ : VP)
    (S : FiniteHierarchySolvers (twistedHierarchyOperators hT G M κ))
    {P : ℕ} (hP : 2 ≤ P) (leadingSwitch completionSwitch parentResidual : VP)
    (hR : (twistedHierarchyOperators hT G M κ).average parentResidual = parentResidual)
    (leading : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ))
    (hL : (twistedHierarchyOperators hT G M κ).material leading.V +
      (twistedHierarchyOperators hT G M κ).phaseGrad leading.p = leadingSwitch)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) (hp : DifferentiableAt ℝ (p t) x)
    (hG : ∀ a s, G.val.val.val (t, a, s) = fderiv ℝ (X t 0) (X 0 t a))
    (hM : ∀ a s, M.val.val.val (t, a, s) = fderiv ℝ (U t) (X 0 t a))
    (hκ : ∀ a s, κ.val.val.val (t, a, s) = labelWaveVector X 0 a k t)
    (hRphys : ∀ a s, parentResidual.val.val.val (t, a, s) =
      momentumResidual (Icc 0 T) U p t (X 0 t a)) :
    let O := twistedHierarchyOperators hT G M κ
    let A : Velocity := fun r => X r 0
    let u := S.construct P completionSwitch parentResidual hR leading
    momentumResidual (Icc 0 T)
      (U + HierarchySmoothProfile.graphRead A k (u.velocity P).val.val)
      (p + HierarchySmoothProfile.graphRead A k (u.pressure P).val.val) t x =
        HierarchySmoothProfile.graphRead A k
          (O.remainder u P + (leadingSwitch + completionSwitch)).val.val t x := by
  let O := twistedHierarchyOperators hT G M κ
  let O₀ := HierarchySmoothProfile.hierarchyConcreteOperators hT G.val.val M.val.val κ.val.val
  let A : Velocity := fun r => X r 0
  let u := S.construct P completionSwitch parentResidual hR leading
  let W := u.velocity P
  let Q := u.pressure P
  let z := hierarchyGraphPoint A k t x
  have hm := S.construct_momentum hP leadingSwitch completionSwitch parentResidual hR leading hL
  have hEq := congrArg (fun F : VP => F.val.val) hm
  change O₀.material W.val.val + O₀.labelAdv W.val.val W.val.val + O₀.phaseAdv W.val.val W.val.val +
    O₀.labelGrad Q.val.val + O₀.phaseGrad Q.val.val + parentResidual.val.val =
    (O.remainder u P + (leadingSwitch + completionSwitch)).val.val at hEq
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  have hInv : X 0 t (A t x) = x := (hX.inverse hLip (left_mem_Icc.mpr hT.le) ht).2 x
  have hRz : parentResidual.val.val.val z = momentumResidual (Icc 0 T) U p t x := by
    change parentResidual.val.val.val (t, A t x, ⟪k, A t x⟫_ℝ) = _
    rw [hRphys, hInv]
  change momentumResidual (Icc 0 T) (U + HierarchySmoothProfile.graphRead A k W.val.val)
    (p + HierarchySmoothProfile.graphRead A k Q.val.val) t x =
      HierarchySmoothProfile.graphRead A k (O.remainder u P + (leadingSwitch + completionSwitch)).val.val t x
  rw [HierarchySmoothProfile.momentumResidual_graphRead_parent hT hX hU hper hAreg
    G.val.val M.val.val κ.val.val W.val.val Q.val.val k ht x hp hG hM hκ, ← hRz]
  change (O₀.material W.val.val + O₀.labelAdv W.val.val W.val.val + O₀.phaseAdv W.val.val W.val.val +
    O₀.labelGrad Q.val.val + O₀.phaseGrad Q.val.val + parentResidual.val.val).val z =
      (O.remainder u P + (leadingSwitch + completionSwitch)).val.val.val z
  rw [hEq]

end HierarchyTwistedProfile

section GraphSymmetry

variable {E : Type*}

/-- Affine periodicity of the inverse labels and compatibility of the
profile with the carrier shift give periodicity on the Eulerian graph. -/
theorem spatiallyPeriodic_transportedProfile {A : Velocity} {k : Vec3}
    {f : ℝ → Vec3 → ℝ → E} {t : ℝ}
    (hA : ∀ (n : Fin 3 → ℤ) x, A t (x + latticeVector n) = A t x + latticeVector n)
    (hf : ∀ (n : Fin 3 → ℤ) a s,
      f t (a + latticeVector n) (s + ⟪k, latticeVector n⟫_ℝ) = f t a s) :
    SpatiallyPeriodic (transportedProfile A k f t) := by
  intro n x
  simpa only [transportedProfile, hA n x, inner_add_right] using
    hf n (A t x) ⟪k, A t x⟫_ℝ

/-- Reflection in the Eulerian variable reflects both the label and the phase. -/
theorem transportedProfile_neg_equivariant {A : Velocity} {k : Vec3}
    {f : ℝ → Vec3 → ℝ → E} {t : ℝ} {R : E → E}
    (hA : Function.Odd (A t)) (hf : ∀ a s, f t (-a) (-s) = R (f t a s)) (x : Vec3) :
    transportedProfile A k f t (-x) = R (transportedProfile A k f t x) := by
  simpa only [transportedProfile, hA x, inner_neg_right] using hf (A t x) ⟪k, A t x⟫_ℝ

end GraphSymmetry

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Eulerian readout of a skew-periodic phase profile. -/
def graphRead (A : Velocity) (f : HierarchyTwistedProfile T k E) : ℝ → Vec3 → E :=
  HierarchySmoothProfile.graphRead A k f.val.val

/-- If `A t (x + n) = A t x + n` for the vectors `n` of the lattice, then the field read from a
profile of the expansion is periodic in the position at the time `t`. -/
theorem spatiallyPeriodic_graphRead (A : Velocity) (f : HierarchyTwistedProfile T k E) (t : ℝ)
    (hA : ∀ (n : Fin 3 → ℤ) x, A t (x + latticeVector n) = A t x + latticeVector n) :
    SpatiallyPeriodic (graphRead A f t) :=
  spatiallyPeriodic_transportedProfile (k := k) (f := fun r a s => f.val.val.val (r, a, s))
    hA (fun n a s => twistedSlice f t a s n)

/-- Actual inverse parent labels supply the affine lattice shift. Statement: for the flow `X`
on `[0, T]`, `T > 0`, of a smooth periodic velocity, and every profile `f` of the expansion,
the field `f♮` read with the inverse flow is periodic in the position at each time of
`[0, T]`. This is why a wave vector `k` outside the lattice still gives a periodic velocity:
the profile is invariant under `(a, s) ↦ (a + n, s + k·n)`, and the inverse flow maps `x + n`
to `A(t, x) + n`. -/
theorem spatiallyPeriodic_inverseParentGraphRead
    {U : Velocity} {X : ℝ → Velocity} (hT : 0 < T) (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ r ∈ Icc 0 T, SpatiallyPeriodic (U r))
    (f : HierarchyTwistedProfile T k E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    SpatiallyPeriodic (graphRead (fun r => X r 0) f t) := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  exact spatiallyPeriodic_graphRead _ f t
    (hX.add_latticeVector hLip hper ht (left_mem_Icc.mpr hT.le))

/-- Joint label-phase reflection gives the same parity on the graph. -/
theorem graphRead_reflection (A : Velocity) (f : HierarchyTwistedProfile T k E) {t : ℝ}
    (hA : Function.Odd (A t)) {sign : ℝ}
    (hf : HierarchyProfileReflectionParity sign f.val.val.val) (x : Vec3) :
    graphRead A f t (-x) = sign • graphRead A f t x :=
  transportedProfile_neg_equivariant (k := k) (f := fun r a s => f.val.val.val (r, a, s))
    (R := fun v : E => sign • v) hA (fun a s => hf (t, a, s)) x

/-- For an odd parent, the parity of the skew-periodic profile is
also its Eulerian spatial parity. Statement: for the flow `X` on `[0, T]`, `T > 0`, of a
smooth, periodic velocity that is odd at each time, and a profile `f` of the expansion with
`f(t, -a, -s) = sign • f(t, a, s)`, the field `f♮` read with the inverse flow satisfies
`f♮(t, -x) = sign • f♮(t, x)` at each time of `[0, T]`. With `sign = -1` this gives the oddness
of the velocity and of the residual of a step, and with `sign = 1` the evenness of its
pressure. The proof uses that the flow of an odd velocity is odd. -/
theorem inverseParentGraphRead_reflection
    {U : Velocity} {X : ℝ → Velocity} (hT : 0 < T) (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ r ∈ Icc 0 T, SpatiallyPeriodic (U r))
    (hodd : ∀ r ∈ Icc 0 T, Function.Odd (U r))
    (f : HierarchyTwistedProfile T k E) {sign : ℝ}
    (hf : HierarchyProfileReflectionParity sign f.val.val.val) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : Vec3) :
    graphRead (fun r => X r 0) f t (-x) = sign • graphRead (fun r => X r 0) f t x := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  exact graphRead_reflection (fun r => X r 0) f (t := t)
    (hX.odd hLip hodd ht (left_mem_Icc.mpr hT.le)) hf x

end HierarchyTwistedProfile

end
end TorusEuler

namespace TorusEuler.HierarchySmoothProfile

noncomputable section

variable {T : ℝ}

local notation "VP" => HierarchySmoothProfile T Vec3
local notation "SP" => HierarchySmoothProfile T ℝ
local notation "VPmap" => HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)

/-- The trace of a linear map of `ℝ³`, as a continuous linear form on the space of such
maps. -/
def profileTraceCLM : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D => LinearMap.trace ℝ Vec3 D.toLinearMap
      map_add' := fun D E => (LinearMap.trace ℝ Vec3).map_add D.toLinearMap E.toLinearMap
      map_smul' := fun c D => (LinearMap.trace ℝ Vec3).map_smul c D.toLinearMap }

/-- The slow divergence contracts the label derivative with the inverse-flow
differential in the Eulerian directions. -/
def profileLabelDivergence (hT : 0 < T) (G : VPmap) : VP →ₗ[ℝ] SP :=
  (map profileTraceCLM).comp (((applyField.flip G).comp
    (map (compL ℝ Vec3 Vec3 Vec3))).comp (profileLabelDifferential hT))

/-- At a time of `[0, T]` the label divergence of `W` at `(t, a, s)` is the trace of the label
derivative of `W` composed with the coefficient `G`. -/
theorem profileLabelDivergence_apply (hT : 0 < T) (G : VPmap) (W : VP)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (profileLabelDivergence hT G W).val (t, a, s) =
      LinearMap.trace ℝ Vec3
        (((fderiv ℝ (fun b => W.val (t, b, s)) a).comp (G.val (t, a, s))).toLinearMap) := by
  have hx : (t, a, s) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  simp only [profileLabelDivergence, LinearMap.comp_apply, LinearMap.flip_apply, map_apply _ _ hx,
    applyField_eval _ _ hx, profileLabelDifferential_apply_eq_fderiv hT W ht]
  rfl

/-- The fast divergence contracts the phase derivative with the transported covector. -/
def profilePhaseDivergence (hT : 0 < T) (κ : VP) : VP →ₗ[ℝ] SP :=
  (applyField (map (innerSL ℝ) κ)).comp (derivativeAlong hT (constant (0, 0, 1)))

/-- At a time of `[0, T]` the phase divergence of `W` at `(t, a, s)` is `κ·∂ₛW`. -/
theorem profilePhaseDivergence_apply (hT : 0 < T) (κ W : VP)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (profilePhaseDivergence hT κ W).val (t, a, s) =
      ⟪κ.val (t, a, s), deriv (fun r => W.val (t, a, r)) s⟫_ℝ := by
  have hx : (t, a, s) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  simp only [profilePhaseDivergence, LinearMap.comp_apply, map_apply _ _ hx,
    applyField_eval _ _ hx, derivativeAlong_apply _ _ _ hx, constant_apply _ hx,
    (hasDerivAt_profilePhase W ht a s).deriv]
  rfl

/-- The total divergence operator for a vector profile at arbitrary label and phase: the sum
`d̃·W = d·W + κ·∂ₛW` of the label divergence and the phase divergence, for the coefficient
profiles `G` and `κ`. Read on the graph it is the divergence in the position of the field
`W♮` (`divergence_transportedSmoothProfile`), so `d̃·W = 0` for the total profile of the
expansion gives a divergence-free velocity. -/
def profileTotalDivergence (hT : 0 < T) (G : VPmap) (κ : VP) : VP →ₗ[ℝ] SP :=
  profileLabelDivergence hT G + profilePhaseDivergence hT κ

/-- At a time of `[0, T]` the total divergence of `W` at `(t, a, s)` is the sum over the three
coordinates `i` of the component `i` of the derivative of `W` in the label direction `G eᵢ`,
plus `κ·∂ₛW`. -/
theorem profileTotalDivergence_apply (hT : 0 < T) (G : VPmap) (κ W : VP)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (profileTotalDivergence hT G κ W).val (t, a, s) =
      (∑ i : Fin 3, (fderiv ℝ (fun b => W.val (t, b, s)) a
        (G.val (t, a, s) (EuclideanSpace.single i 1))) i) +
      ⟪κ.val (t, a, s), deriv (fun r => W.val (t, a, r)) s⟫_ℝ := by
  simp only [profileTotalDivergence, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    profileLabelDivergence_apply hT G W ht, profilePhaseDivergence_apply hT κ W ht]
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- The profile divergence evaluated on the phase graph equals ordinary
Eulerian divergence, including at a time-slab endpoint. Statement: let `t ∈ [0, T]`, let
`A t` have the derivative `Ax` at `x`, and let the coefficient profiles have the values
`G = Ax` and `κ = Axᵀ k` at the point of the graph over `(t, x)`. Then for every smooth vector
profile `W`, the divergence of `W♮(t, ·)` at `x` is the total divergence `d̃·W` at the point
`(t, A t x, k·A t x)`. This is the identity `div f♮ = (d̃·f)♮` of Section 3.1, which Lemma 5.8
uses for `div V = 0`. The proof takes the trace of the derivative of `W♮`. -/
theorem divergence_transportedSmoothProfile (hT : 0 < T) (G : VPmap) (κ W : VP)
    {A : Velocity} {k x : Vec3} {t : ℝ} (ht : t ∈ Icc 0 T)
    {Ax : Vec3 →L[ℝ] Vec3} (hA : HasFDerivAt (A t) Ax x)
    (hG : G.val (t, A t x, ⟪k, A t x⟫_ℝ) = Ax)
    (hκ : κ.val (t, A t x, ⟪k, A t x⟫_ℝ) = Ax.adjoint k) :
    divergence (transportedProfile A k (fun r a s => W.val (r, a, s)) t) x =
      (profileTotalDivergence hT G κ W).val (t, A t x, ⟪k, A t x⟫_ℝ) := by
  have hW := ((contDiff_labelPhase_slice W ht).differentiable (by simp)
    (A t x, ⟪k, A t x⟫_ℝ))
  rw [divergence_transportedHierarchy hA (hasFDerivAt_profile_partials hW)]
  simp only [profileTotalDivergence, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    profileLabelDivergence_apply hT G W ht, profilePhaseDivergence_apply hT κ W ht, hG, hκ]

/-- A zero profile divergence transports to zero Eulerian divergence. -/
theorem divergence_transportedSmoothProfile_eq_zero (hT : 0 < T) (G : VPmap) (κ W : VP)
    {A : Velocity} {k x : Vec3} {t : ℝ} (ht : t ∈ Icc 0 T)
    {Ax : Vec3 →L[ℝ] Vec3} (hA : HasFDerivAt (A t) Ax x)
    (hG : G.val (t, A t x, ⟪k, A t x⟫_ℝ) = Ax)
    (hκ : κ.val (t, A t x, ⟪k, A t x⟫_ℝ) = Ax.adjoint k)
    (hW : profileTotalDivergence hT G κ W = 0) :
    divergence (transportedProfile A k (fun r a s => W.val (r, a, s)) t) x = 0 := by
  rw [divergence_transportedSmoothProfile hT G κ W ht hA hG hκ, hW]
  rfl

/-- Every label is covered by the inverse chart, so the pointwise
curl cancellation is zero as a smooth profile. -/
theorem profileTotalDivergence_completion_eq_zero (hT : 0 < T) (G : VPmap) (κ V : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0)
    {A : Velocity} (k : Vec3)
    (hA : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (A t))
    (hsurj : ∀ t ∈ Icc 0 T, Function.Surjective (A t))
    (hG : ∀ t ∈ Icc 0 T, ∀ y s, G.val (t, A t y, s) = fderiv ℝ (A t) y)
    (hκflow : ∀ t ∈ Icc 0 T, ∀ y s, κ.val (t, A t y, s) = (fderiv ℝ (A t) y).adjoint k)
    (htrans : ∀ t ∈ Icc 0 T, ∀ a s, ⟪κ.val (t, a, 0), V.val (t, a, s)⟫_ℝ = 0) :
    profileTotalDivergence hT G κ (V + profileCompletion hT G κ hκ V) = 0 := by
  apply HierarchySmoothProfile.ext
  rintro ⟨t, a, s⟩ hx
  have ht : t ∈ Icc 0 T := hx.1
  obtain ⟨x, rfl⟩ := hsurj t ht a
  let W := V + profileCompletion hT G κ hκ V
  change (profileTotalDivergence hT G κ W).val (t, A t x, s) = 0
  rw [profileTotalDivergence_apply hT G κ W ht, hG t ht x s, hκflow t ht x s]
  have hcancel := profileCompletion_slowFastDivergence hT G κ V hκ ht (hA t ht) k
    (hG t ht) (fun y => hκflow t ht y 0) (htrans t ht) x s
  change (∑ i : Fin 3, (fderiv ℝ (fun a => W.val (t, a, s)) (A t x)
    (fderiv ℝ (A t) x (EuclideanSpace.single i 1))) i) +
      ⟪κ.val (t, A t x, 0), deriv (fun r => W.val (t, A t x, r)) s⟫_ℝ = 0 at hcancel
  rwa [hκflow t ht x 0] at hcancel

end

end TorusEuler.HierarchySmoothProfile

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "VPmap" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "base" => HierarchySmoothProfile.profileTotalDivergence

end
end TorusEuler.HierarchyTwistedProfile

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "VPmap" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

set_option maxHeartbeats 600000 in
/-- Vanishing fast advection on all twisted test profiles forces transversality.
A phase derivative can attain a nonzero prescribed direction at every point. -/
theorem transverse_of_phaseAdv_eq_zero (hT : 0 < T) (G M : VPmap) (κ u : VP)
    (hu : ∀ v : VP, (twistedHierarchyOperators hT G M κ).phaseAdv u v = 0) :
    ∀ x ∈ hierarchyProfileSlab T, ⟪κ.val.val.val x, u.val.val.val x⟫_ℝ = 0 := by
  rintro ⟨t, a, s⟩ hx
  let e : Vec3 := EuclideanSpace.single 0 1
  have he : e ≠ 0 := by simp [e, EuclideanSpace.single]
  let c : ℝ := s - ⟪k, a⟫_ℝ
  let f (y : HierarchyProfilePoint) : Vec3 :=
    Real.sin (2 * Real.pi * (y.2.2 - ⟪k, y.2.1⟫_ℝ - c)) • e
  have hf : ContDiffOn ℝ ∞ f (hierarchyProfileSlab T) := by
    have harg : ContDiff ℝ ∞ (fun y : HierarchyProfilePoint => y.2.2 - ⟪k, y.2.1⟫_ℝ - c) :=
      (contDiff_snd.snd.sub ((innerSL ℝ k).contDiff.comp contDiff_snd.fst)).sub contDiff_const
    exact ((contDiff_const.mul harg).sin.smul contDiff_const).contDiffOn
  have hphase : Function.Periodic f hierarchyPhasePeriod := by
    rintro ⟨r, b, z⟩
    simp only [f, hierarchyPhasePeriod, Prod.mk_add_mk, add_zero]
    rw [show 2 * Real.pi * (z + 1 - ⟪k, b⟫_ℝ - c) =
      2 * Real.pi * (z - ⟪k, b⟫_ℝ - c) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have htwist (n : Fin 3 → ℤ) : Function.Periodic f (hierarchyLatticeShift k n) := by
    rintro ⟨r, b, z⟩
    simp only [add_hierarchyLatticeShift, f, inner_add_right]
    rw [show z + ⟪k, latticeVector n⟫_ℝ - (⟪k, b⟫_ℝ + ⟪k, latticeVector n⟫_ℝ) - c =
      z - ⟪k, b⟫_ℝ - c by ring]
  let v : VP := ofSmooth f hf hphase htwist
  have hv : (fun r => v.val.val.val (t, a, r)) = fun r =>
      Real.sin (2 * Real.pi * (r - ⟪k, a⟫_ℝ - c)) • e :=
    funext fun r => ofSmooth_eval hf hphase htwist ⟨hx.1, mem_univ _⟩
  have hD : HasDerivAt (fun r => Real.sin (2 * Real.pi * (r - ⟪k, a⟫_ℝ - c)) • e)
      ((2 * Real.pi) • e) s := by
    have h := (((hasDerivAt_id s).sub_const ⟪k, a⟫_ℝ).sub_const c).const_mul (2 * Real.pi)
    have hsin := h.sin.smul_const e
    simpa [c] using hsin
  have hD' : fderivWithin ℝ v.val.val.val (hierarchyProfileSlab T) (t, a, s) (0, 0, 1) =
      (2 * Real.pi) • e := by
    have h := HierarchySmoothProfile.hasDerivAt_profilePhase v.val.val hx.1 a s
    rw [hv] at h
    exact h.unique hD
  have hz := congrArg (fun w : VP => w.val.val.val (t, a, s)) (hu v)
  change ((twistedHierarchyOperators hT G M κ).phaseAdv u v).val.val.val (t, a, s) = 0 at hz
  rw [twistedHierarchyOperators_phaseAdv_val,
    HierarchyPeriodicProfile.periodicHierarchyOperators_phaseAdv_val] at hz
  change (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.phaseDirections κ.val.val)
    u.val.val v.val.val).val (t, a, s) = 0 at hz
  rw [HierarchySmoothProfile.advect_apply hT _ u.val.val v.val.val hx,
    HierarchySmoothProfile.phaseDirections_apply κ.val.val u.val.val hx] at hz
  let b : ℝ := ⟪κ.val.val.val (t, a, s), u.val.val.val (t, a, s)⟫_ℝ
  have hb : ((0, 0, b) : HierarchyProfilePoint) = b • ((0, 0, 1) : HierarchyProfilePoint) := by simp
  change fderivWithin ℝ v.val.val.val (hierarchyProfileSlab T) (t, a, s) (0, 0, b) = 0 at hz
  rw [hb, map_smul, hD', smul_smul] at hz
  exact (mul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right he)).resolve_right
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)

/-- The concrete twisted completion gives the solenoidal input required
by `construct_divergence_eq_zero`. The transverse-output equation alone
supplies pointwise transversality via the skew-periodic probe.
Statement: let the wave vector profile `κ` not depend on the phase and not vanish on the slab,
and let the profiles `G` and `κ` have, at the label `A t y` and every phase, the values
`Dₓ(A t)(y)` and `(Dₓ(A t)(y))ᵀ k`, for a map `A t` that is `C²` and onto at each time of
`[0, T]`. Then for every transverse output `o` of the operators, the total divergence of
`o.V` plus its divergence correction is zero as a profile. This is the first identity of
(3.6), `V + C[V] = d̃ × Q[V]`, in the form `d̃·(V + C[V]) = 0`, for every oscillation of the
expansion. The proof gets `κ·V = 0` from the fact that `V` does not advect the phase
(`transverse_of_phaseAdv_eq_zero`) and applies `profileTotalDivergence_completion_eq_zero`. -/
theorem profileTotalDivergence_completedOutput_eq_zero
    (hT : 0 < T) (G M : VPmap) (κ : VP)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0)
    (o : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ)) {A : Velocity}
    (hA : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (A t))
    (hsurj : ∀ t ∈ Icc 0 T, Function.Surjective (A t))
    (hG : ∀ t ∈ Icc 0 T, ∀ y s, G.val.val.val (t, A t y, s) = fderiv ℝ (A t) y)
    (hκflow : ∀ t ∈ Icc 0 T, ∀ y s,
      κ.val.val.val (t, A t y, s) = (fderiv ℝ (A t) y).adjoint k) :
    HierarchySmoothProfile.profileTotalDivergence hT G.val.val κ.val.val
      (o.V + complete hT G κ hκPhase hκ o.V).val.val = 0 := by
  have ho : profilePhaseAverage hT o.V = 0 := o.average_V
  have htrans := transverse_of_phaseAdv_eq_zero hT G M κ o.V o.phaseAdv_V
  change HierarchySmoothProfile.profileTotalDivergence hT G.val.val κ.val.val
    (o.V.val.val + (complete hT G κ hκPhase hκ o.V).val.val) = 0
  rw [complete_val_val_of_phaseMean_zero hT G κ hκPhase hκ o.V ho]
  apply HierarchySmoothProfile.profileTotalDivergence_completion_eq_zero
    hT G.val.val κ.val.val o.V.val.val hκ k hA hsurj hG hκflow
  intro t ht a s
  have he : κ.val.val.val (t, a, s) = κ.val.val.val (t, a, 0) :=
    hκPhase (t, a, 0) ⟨ht, mem_univ _⟩ s
  rw [← he]
  exact htrans (t, a, s) ⟨ht, mem_univ _⟩

end

end TorusEuler.HierarchyTwistedProfile
