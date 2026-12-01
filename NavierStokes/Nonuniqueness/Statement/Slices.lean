/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Statement
public import PDE.Fluid.NavierStokes.Nonuniqueness.Statement
public import PDE.Fluid.NavierStokes.LocalEnergy.WeakGradient
public import PDE.FDeriv.SpaceTime

/-!
# Solutions in the variables `(t, x)`

`Statement` writes a velocity as `u : ℝ → ℝ³ → ℝ³`, the library as a field on spacetime
`ℝ^(3 + 1)` with time in coordinate `0`. For a suitable Leray–Hopf solution `sol` of
the unforced problem, `velocity sol t x = sol.u (t, x)`, `pressure sol t x = sol.p (t, x)`, and
`gradient sol t x j` is the classical spatial derivative `∂ⱼ` of the slice `velocity sol t`.

When the velocity is smooth on the open slab `(0, 1) × ℝ³`, the slices are smooth, the gradient
is jointly continuous there, and for a solution with horizon one the stored weak gradient `sol.Du`
agrees with `gradient` almost everywhere on every slice with `t ∈ (0, 1)` (`du_slice_ae_eq`).
-/

@[expose] public section

open MeasureTheory Set Function Filter IncompressibleFlow PDE.Common
open scoped ContDiff ENNReal Topology

namespace NavierStokes.Nonuniqueness.Statement

open PDE

variable {u₀ : ℝ^3 → ℝ^3} {hu₀ : DistributionallyDivergenceFree u₀}

/-- The velocity of `sol` in the variables `(t, x)`. -/
noncomputable def velocity (sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)) (t : ℝ)
    (x : ℝ^3) : ℝ^3 :=
  sol.u (timeSpaceCons t x)

/-- The pressure of `sol` in the variables `(t, x)`. -/
noncomputable def pressure (sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)) (t : ℝ)
    (x : ℝ^3) : ℝ :=
  sol.p (timeSpaceCons t x)

/-- The classical spatial derivative `∂ⱼ` of the velocity slice at time `t`. -/
noncomputable def gradient (sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)) (t : ℝ)
    (x : ℝ^3) (j : Fin 3) : ℝ^3 :=
  fderiv ℝ (velocity sol t) x (EuclideanSpace.single j 1)

variable (sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀))

/-- The velocity is smooth at the points of the open slab `(0, 1) × ℝ³`. -/
def SmoothOnSlab : Prop :=
  ∀ z ∈ finiteTimeDomain 3 1, ContDiffAt ℝ (⊤ : ℕ∞) sol.u z

variable {sol}

/-- At a time of `(0, 1)` the velocity slice is smooth. -/
theorem contDiff_velocity (hu : SmoothOnSlab sol) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (velocity sol t) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (hu _ (timeSpaceCons_mem_finiteTimeDomain ht x)).comp x
    (contDiff_timeSpaceCons_spatial 3 t).contDiffAt

/-- The velocity is jointly smooth on `(0, 1) × ℝ³`. -/
theorem contDiffOn_velocity (hu : SmoothOnSlab sol) :
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (velocity sol)) (Ioo 0 1 ×ˢ univ) := fun p hp ↦
  ((hu _ (timeSpaceCons_mem_finiteTimeDomain hp.1 p.2)).comp p
    (contDiff_timeSpaceCons_uncurry 3).contDiffAt).contDiffWithinAt

/-- On the open slab the slice derivative is the spatial part of the spacetime derivative. -/
theorem fderiv_velocity_eq (hu : SmoothOnSlab sol) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ^3) :
    fderiv ℝ (velocity sol t) x =
      (fderiv ℝ (uncurry (velocity sol)) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^3)) := by
  have hd : DifferentiableAt ℝ (uncurry (velocity sol)) (t, x) :=
    ((contDiffOn_velocity hu).differentiableOn (by simp) _ ⟨ht, mem_univ _⟩).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have hcomp : velocity sol t = uncurry (velocity sol) ∘ fun y ↦ (t, y) := rfl
  rw [hcomp, fderiv_comp x (by simpa using hd) (by fun_prop)]
  congr 1
  exact (hasFDerivAt_prodMk_right t x).fderiv

/-- The gradient is jointly continuous on the open slab. -/
theorem continuousOn_gradient (hu : SmoothOnSlab sol) :
    ContinuousOn (uncurry (gradient sol)) (Ioo 0 1 ×ˢ univ) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ^3 ↦ fderiv ℝ (uncurry (velocity sol)) p)
      (Ioo 0 1 ×ˢ univ) :=
    (contDiffOn_velocity hu).continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ)
      (by simp)
  refine continuousOn_pi.mpr fun j ↦ ?_
  refine (hc.clm_apply (continuousOn_const (c := ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))))
    ).congr fun p hp ↦ ?_
  simp only [uncurry, gradient, fderiv_velocity_eq hu hp.1 p.2]
  rfl

/-- At a time of `(0, 1)` the stored weak gradient is the classical gradient almost everywhere:
`sol.Du (t, x) (i, j) = ∂ⱼ uᵢ(t, x)`. -/
theorem du_slice_ae_eq (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ x ∂volume, ∀ i j : Fin 3, sol.Du (timeSpaceCons t x) (i, j) = gradient sol t x j i := by
  have hu' : ∀ z ∈ finiteTimeDomain 3 sol.T, ContDiffAt ℝ 1 sol.u z := fun z hz ↦
    (hu z (by rwa [hT] at hz)).of_le (by exact_mod_cast le_top)
  have h := sol.toPressureWeakSolution.gradient_slice_ae_eq_of_positiveTime_regular hu'
    (t := t) (by rw [hT]; exact ht)
  filter_upwards [h] with x hx i j
  have hx' := congrArg (fun M : SpatialMatrix 3 ↦ M (i, j)) hx
  simp only at hx'
  change sol.Du (timeSpaceCons t x) (i, j) = _ at hx'
  rw [hx', spatialVelocityGradient_apply]
  have hd : DifferentiableAt ℝ sol.u (timeSpaceCons t x) :=
    (hu _ (timeSpaceCons_mem_finiteTimeDomain ht x)).differentiableAt (by simp)
  have hdi : DifferentiableAt ℝ (fun y ↦ sol.u y i) (timeSpaceCons t x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ hd
  rw [← partialDeriv_timeSpaceCons_spatial j (fun y ↦ sol.u y i) t x hdi]
  have hdv : DifferentiableAt ℝ (velocity sol t) x :=
    ((contDiff_velocity hu ht).differentiable (by simp)) x
  change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i : ℝ^3 →L[ℝ] ℝ) ∘ velocity sol t) x _ = _
  rw [fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hdv,
    (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]
  rfl

end NavierStokes.Nonuniqueness.Statement
