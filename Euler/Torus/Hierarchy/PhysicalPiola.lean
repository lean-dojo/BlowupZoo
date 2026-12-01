/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyPhysicalPiola.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ParentGeometry
public import Euler.Torus.Hierarchy.PhysicalGraph

/-!
# The mean corrections are divergence free

The mean of a level is `B = (DₐX) v` with `div_a v = 0` in the labels, and we show that `d̃·B`, its
divergence in the position, vanishes too. By
`TorusEuler.HierarchyTwistedProfile.ParentGeometry.physicalSolvers_mean_divergence_eq_zero`, if `U`
is smooth, periodic and divergence free and `T ≤ 1`, the mean `B` that `physicalSolvers` selects for
a source equal to its phase average has `d̃·B = 0`. The proof is the Piola identity with
`det DₐX = 1`. `Euler.Torus.Hierarchy.PhysicalApproximation` uses it to show that the velocity of a
step is divergence free.

## Motivation

The mean equation (5.11) of the paper (Section 5.3) asks for `d · B = 0`, the divergence of the
mean correction in Eulerian coordinates. The endpoint inverse of Theorem 4.2 gives something
else: a label velocity `v = z_t` with `div_a v = 0`, and the mean is `B = (DₐX) v`. Why is `B`
divergence free? This module proves it for the mean of every level of the expansion over a
parent. It is the clause `d̃ · W = 0` of Proposition 5.4 for the means, and with it the new
velocity of a step is divergence free (Lemma 5.8). The solution of Theorem 1.1 is the limit of
the sequence that these steps build.

## The idea

The flow of a divergence-free velocity preserves volume, so `det DₐX = 1`. For such a map the
Piola identity says that pushing a vector field forward by `DₐX` does not change its divergence:
the Eulerian divergence of `(DₐX) v` at `X(t, a)` is the label divergence of `v` at `a`. In
profile form the Eulerian divergence is `d̃ · B = d · B + κ · ∂ₛB` with `d = (DₐX)⁻ᵀ ∇ₐ`. A mean
does not depend on the phase, so the second term vanishes, and the first is the trace of
`(∇ₐB) (DₐX)⁻¹`, which the Piola identity equates with `div_a v = 0`.

## Main results

* **all** `TorusEuler.HierarchyTwistedProfile.ParentGeometry.meanResult_divergence_eq_zero`: for
  every smooth, periodic, divergence-free velocity `U` with label flow `X` on `[0, T]`, every
  record `ParentGeometry` of its coefficients and every result `out` of the mean solve with
  these coefficients (a record `MeanResult`, for any source), the mean `out.output.B` has total
  profile divergence zero: `d̃ · B = 0` at every point of the slab.
* **all**
  `TorusEuler.HierarchyTwistedProfile.ParentGeometry.physicalSolvers_mean_divergence_eq_zero`:
  under the same hypotheses and `T ≤ 1`, the mean that `physicalSolvers` selects for any source
  that equals its phase average has total profile divergence zero.

## Relations

The Piola identity for the mean is
`TorusEuler.trace_endpointPhysicalMean_eq_zero_of_volumePreserving`
(`Euler.Torus.Endpoint.PhysicalMeanSolve`), and `det DₐX = 1` is
`TorusEuler.IsLabelFlowOn.det_labelDerivative` (`Euler.Torus.Flow.LabelFlowGeometry`). The fields
`velocity_divergence` and `mean_velocity` of `TorusEuler.HierarchyTwistedProfile.MeanResult`
(`Euler.Torus.Hierarchy.PhysicalSolvers`) say that `div_a v = 0` and `B = (DₐX) v`. The total
divergence is `TorusEuler.HierarchySmoothProfile.profileTotalDivergence`
(`Euler.Torus.Hierarchy.PhysicalGraph`). The second theorem is the first applied to
`TorusEuler.HierarchyTwistedProfile.solveMean`. It is the hypothesis on the means in
`TorusEuler.FiniteHierarchySolvers.construct_divergence_eq_zero`, and
`Euler.Torus.Hierarchy.PhysicalApproximation` (theorem `PhysicalApproximationData.assemble`),
`Euler.Torus.Hierarchy.PhysicalPressureBounds` and `Euler.Torus.Paper.HierarchyIdentity` use it
in this way.

## What stays open

The module is about the means only. That a completed oscillation `V_p + C_p` is divergence free
is the curl identity (3.6), proved in `Euler.Torus.Hierarchy.PhysicalGraph`. That the parent is
divergence free is a hypothesis; the stages of the induction have it by (T1) of Theorem 7.1.
-/

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {hT : 0 < T}

/-- The incompressible label displacement velocity has zero total profile divergence after the
coframe transform. Let `U` be smooth, periodic and divergence free on `[0, T]` with label flow
`X`, let `d` be a record of the coefficients of this parent, and let `out` be a result of the
mean solve with these coefficients, for any source `S`. Then the mean `B = out.output.B`
satisfies `d̃ · B = 0`: its total profile divergence `profileTotalDivergence` vanishes. This is the
constraint `d · B = 0` of the mean equation (5.11) of the paper, which the endpoint inverse does
not give directly, and `physicalSolvers_mean_divergence_eq_zero` passes it to the expansion.
The mean is `B = (DₐX) v` with `div_a v = 0`. The phase derivative of `B` vanishes, and the label
part is the trace of `(∇ₐB) (DₐX)⁻¹`, which is `div_a v` by the Piola identity for the
volume-preserving map `X 0 t`. -/
theorem ParentGeometry.meanResult_divergence_eq_zero
    (d : ParentGeometry hT U X k)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (U t) x = 0)
    {S : HierarchyTwistedProfile T k Vec3}
    (out : MeanResult hT d.inverse d.strain d.covector S d.mean) :
    HierarchySmoothProfile.profileTotalDivergence hT d.inverse.val.val d.covector.val.val
      out.output.B.val.val = 0 := by
  have hFlow := hX.contDiffOn_forwardLabelFlow hT hU hper
  apply HierarchySmoothProfile.ext
  rintro ⟨t, a, s⟩ hx
  have ht : t ∈ Icc 0 T := hx.1
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hp : ContDiffOn ℝ ∞ (fun b : Vec3 => (t, b)) univ :=
    contDiffOn_const.prodMk contDiffOn_id
  have hsub : MapsTo (fun b : Vec3 => (t, b)) univ (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    fun b _ => ⟨ht, mem_univ b⟩
  have hXt : ContDiff ℝ ∞ (X 0 t) := contDiffOn_univ.mp (hFlow.comp hp hsub)
  have hv : ContDiff ℝ ∞ (out.velocity t) := contDiffOn_univ.mp (out.velocity_smooth.comp hp hsub)
  have hdet : ∀ᶠ b in 𝓝 a, LinearMap.det (d.mean.deformation (t, toUnitTorus b)).toLinearMap = 1 :=
    Eventually.of_forall fun b => by
      rw [d.deformation_value t ht b]
      exact hX.det_labelDerivative hT (hU.of_le (by simp)) hper hdiv h0 ht b
  have hphase : (fun r => out.output.B.val.val.val (t, a, r)) =
      fun _ => d.mean.deformation (t, toUnitTorus a) (out.velocity t a) :=
    funext (out.mean_velocity t ht a)
  have hfast : deriv (fun r => out.output.B.val.val.val (t, a, r)) s = 0 := by
    rw [hphase]
    simp
  have hslow : LinearMap.trace ℝ Vec3
      (((fderiv ℝ (fun b => out.output.B.val.val.val (t, b, s)) a).comp
        (d.mean.inverse (t, toUnitTorus a))).toLinearMap) = 0 :=
    trace_endpointPhysicalMean_eq_zero_of_volumePreserving
      (X := X 0 t) ((hXt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt)
      (d.deformation_value t ht) (d.mean.inverse_left (toUnitTorus a) t ht) hdet
      ((hv.differentiable (by simp)) a) (out.velocity_divergence t ht a)
      (fun b => out.mean_velocity t ht b s)
  change (HierarchySmoothProfile.profileLabelDivergence hT d.inverse.val.val out.output.B.val.val).val (t, a, s) +
    (HierarchySmoothProfile.profilePhaseDivergence hT d.covector.val.val out.output.B.val.val).val (t, a, s) = 0
  rw [HierarchySmoothProfile.profileLabelDivergence_apply hT _ _ ht,
    HierarchySmoothProfile.profilePhaseDivergence_apply hT _ _ ht, d.mean.inverse_value _ hx,
    hslow, hfast, inner_zero_right, add_zero]

/-- The selected physical mean solver supplies the zero-divergence hypothesis of the graph
construction. For a smooth, periodic, divergence-free parent `U` with label flow `X` on `[0, T]`,
`T ≤ 1`, and a record `d` of its coefficients, the mean that `physicalSolvers` selects for a
source `S` that equals its phase average has total profile divergence zero. This is the
hypothesis on the means in `FiniteHierarchySolvers.construct_divergence_eq_zero`, through which
the whole velocity of the expansion is divergence free (Proposition 5.4 of the paper). It is
`meanResult_divergence_eq_zero` applied to the result `solveMean` of the mean solve. -/
theorem ParentGeometry.physicalSolvers_mean_divergence_eq_zero
    (d : ParentGeometry hT U X k)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (U t) x = 0) (hT₁ : T ≤ 1)
    (S : HierarchyTwistedProfile T k Vec3)
    (hS : (twistedHierarchyOperators hT d.inverse d.strain d.covector).average S = S) :
    HierarchySmoothProfile.profileTotalDivergence hT d.inverse.val.val d.covector.val.val
      ((physicalSolvers hT hT₁ d.inverse d.strain d.covector d.mean d.oscillation).solveMean S hS).val.B.val.val = 0 :=
  d.meanResult_divergence_eq_zero hX hU hper hdiv
    (solveMean hT hT₁ d.inverse d.strain d.covector d.mean S hS)

end

end TorusEuler.HierarchyTwistedProfile
