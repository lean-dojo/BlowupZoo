/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.ProblemStatement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import PDE.Common.Euclidean

/-!
# Regularity and locality of the concrete Navier–Stokes residual

The residual `∂ₜu + (u·∇)u - Δu + ∇p` of `ProblemStatement` is smooth on an open set where `u`
and `p` are, keeps the unit spatial periods of its inputs, and at a point depends only on the
germs of `u` and `p` there.

## Main results

* `contDiffOn_residual`: smooth velocity and pressure have a smooth residual.
* `residual_periods`: the residual keeps the unit spatial periods of its inputs.
* `residual_congr`, `residual_eventuallyEq`, `residual_eqOn`: the residual is local.
* `residual_eq_zero_of_eventually_zero`: a local zero extension has zero residual.
-/

namespace NavierStokes.ResidualRegularity

noncomputable section

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Parameter-dependent spatial differentiation lowers regularity by one.
The output is the Fréchet derivative of each spatial slice. -/
private theorem contDiffOn_space_fderiv {s : Set SpaceTime} {g : SpaceTime → V}
    {m n : WithTop ℕ∞} (hs : IsOpen s) (hg : ContDiffOn ℝ n g s)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun z ↦ fderiv ℝ (fun y : ℝ^3 ↦ g (z.1, y)) z.2) s := by
  intro z hz
  have hpair : ContDiffAt ℝ n
      (Function.uncurry (fun w : SpaceTime ↦ fun y : ℝ^3 ↦ g (w.1, y)))
      (z, z.2) :=
    (hg.contDiffAt (hs.mem_nhds hz)).comp (z, z.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hpair.fderiv contDiffAt_snd hmn).contDiffWithinAt

/-- The time derivative of a smooth velocity is smooth. -/
private theorem contDiffOn_temporalDerivative {s : Set SpaceTime} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z ↦ temporalDerivative u z.1 z.2) s := by
  refine ContDiffOn.clm_apply (fun z hz ↦ ?_) contDiffOn_const
  have hpair : ContDiffAt ℝ ∞
      (Function.uncurry (fun w : SpaceTime ↦ fun t : ℝ ↦ u (t, w.2))) (z, z.1) :=
    (hu.contDiffAt (hs.mem_nhds hz)).comp (z, z.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact (hpair.fderiv contDiffAt_fst (by simp)).contDiffWithinAt

/-- The spatial derivative of a smooth velocity is smooth. -/
theorem contDiffOn_spatialDerivative {s : Set SpaceTime} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z ↦ spatialDerivative u z.1 z.2) s :=
  contDiffOn_space_fderiv hs hu (by simp)

/-- The advection term of a smooth velocity is smooth. -/
private theorem contDiffOn_advection {s : Set SpaceTime} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z ↦ advection u z.1 z.2) s :=
  (contDiffOn_spatialDerivative hs hu).clm_apply hu

/-- The gradient of a smooth pressure is smooth. -/
private theorem contDiffOn_pressureGradient {s : Set SpaceTime} {p : PressureField}
    (hs : IsOpen s) (hp : ContDiffOn ℝ ∞ p s) :
    ContDiffOn ℝ ∞ (fun z ↦ pressureGradient p z.1 z.2) s := by
  unfold pressureGradient
  apply ContDiffOn.sum
  intro i _
  exact ((contDiffOn_space_fderiv hs hp (by simp)).clm_apply contDiffOn_const).smul
    contDiffOn_const

/-- The Laplacian of a smooth velocity is smooth. -/
private theorem contDiffOn_spatialLaplacian {s : Set SpaceTime} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z ↦ spatialLaplacian u z.1 z.2) s := by
  unfold spatialLaplacian
  apply ContDiffOn.sum
  intro i _
  have hdir : ContDiffOn ℝ ∞
      (fun z ↦ spatialDerivative u z.1 z.2 (coordinateVector i)) s :=
    (contDiffOn_spatialDerivative hs hu).clm_apply contDiffOn_const
  exact (contDiffOn_space_fderiv hs hdir (by simp)).clm_apply contDiffOn_const

/-- Jointly smooth velocity and pressure have a jointly smooth residual. -/
theorem contDiffOn_residual {s : Set SpaceTime} {u : VelocityField} {p : PressureField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hp : ContDiffOn ℝ ∞ p s) :
    ContDiffOn ℝ ∞ (fun z ↦ navierStokesResidual u p z.1 z.2) s :=
  (((contDiffOn_temporalDerivative hs hu).add (contDiffOn_advection hs hu)).sub
    (contDiffOn_spatialLaplacian hs hu)).add (contDiffOn_pressureGradient hs hp)

/-! ## Exact spatial periods -/

/-- A spatial unit period passes to the derivative of the spatial
slice. -/
theorem space_fderiv_periods {g : SpaceTime → V} {times : Set ℝ}
    (hg : UnitSpatialPeriodsOn times g) :
    UnitSpatialPeriodsOn times
      (fun z ↦ fderiv ℝ (fun y : ℝ^3 ↦ g (z.1, y)) z.2) := by
  intro t ht x i
  have heq : (fun y : ℝ^3 ↦ g (t, y + coordinateVector i)) =
      (fun y : ℝ^3 ↦ g (t, y)) := by
    funext y
    exact hg t ht y i
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : ℝ^3 ↦ g (t, y))
    (x := x) (coordinateVector i)
  rw [heq] at hd
  exact hd.symm

/-- The concrete residual has the same unit spatial periods as its inputs.
Openness is needed only to pass the period identity through time differentiation. -/
theorem residual_periods {u : VelocityField} {p : PressureField} {times : Set ℝ}
    (htimes : IsOpen times) (hu : UnitSpatialPeriodsOn times u)
    (hp : UnitSpatialPeriodsOn times p) :
    UnitSpatialPeriodsOn times (fun z ↦ navierStokesResidual u p z.1 z.2) := by
  intro t ht x i
  have hD := space_fderiv_periods hu
  have ht' : (fun r : ℝ ↦ u (r, x + coordinateVector i)) =ᶠ[𝓝 t] (fun r : ℝ ↦ u (r, x)) := by
    filter_upwards [htimes.mem_nhds ht] with r hr
    exact hu r hr x i
  have htime : temporalDerivative u t (x + coordinateVector i) = temporalDerivative u t x :=
    congrArg (fun L : ℝ →L[ℝ] ℝ^3 ↦ L 1) ht'.fderiv_eq
  have hadv : advection u t (x + coordinateVector i) = advection u t x :=
    congrArg₂ (fun (L : ℝ^3 →L[ℝ] ℝ^3) (v : ℝ^3) ↦ L v) (hD t ht x i) (hu t ht x i)
  have hlap : spatialLaplacian u t (x + coordinateVector i) = spatialLaplacian u t x :=
    Finset.sum_congr rfl fun j _ ↦ congrArg (fun L : ℝ^3 →L[ℝ] ℝ^3 ↦ L (coordinateVector j))
      (space_fderiv_periods (times := times)
        (g := fun z ↦ spatialDerivative u z.1 z.2 (coordinateVector j))
        (fun r hr y k ↦ congrArg (fun L : ℝ^3 →L[ℝ] ℝ^3 ↦ L (coordinateVector j))
          (hD r hr y k)) t ht x i)
  have hgrad : pressureGradient p t (x + coordinateVector i) = pressureGradient p t x :=
    congrArg (fun L : ℝ^3 →L[ℝ] ℝ ↦ ∑ j : Fin 3, (L (coordinateVector j)) • coordinateVector j)
      (space_fderiv_periods hp t ht x i)
  unfold navierStokesResidual
  dsimp only
  rw [htime, hadv, hlap, hgrad]

/-! ## Locality -/

/-- The spatial derivative at a point depends only on the germ there. -/
theorem space_fderiv_congr {f g : SpaceTime → V} {z : SpaceTime}
    (h : f =ᶠ[𝓝 z] g) :
    fderiv ℝ (fun y : ℝ^3 ↦ f (z.1, y)) z.2 =
      fderiv ℝ (fun y : ℝ^3 ↦ g (z.1, y)) z.2 := by
  have hslice : (fun y : ℝ^3 ↦ f (z.1, y)) =ᶠ[𝓝 z.2]
      (fun y : ℝ^3 ↦ g (z.1, y)) :=
    h.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  exact hslice.fderiv_eq

/-- The time derivative of the velocity depends only on its germ. -/
theorem temporalDerivative_congr {u v : VelocityField} {z : SpaceTime}
    (h : u =ᶠ[𝓝 z] v) :
    temporalDerivative u z.1 z.2 = temporalDerivative v z.1 z.2 := by
  unfold temporalDerivative
  have hslice : (fun t : ℝ ↦ u (t, z.2)) =ᶠ[𝓝 z.1] (fun t : ℝ ↦ v (t, z.2)) :=
    h.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  rw [hslice.fderiv_eq]

/-- The spatial derivative of the velocity depends only on its germ. -/
private theorem spatialDerivative_congr {u v : VelocityField} {z : SpaceTime}
    (h : u =ᶠ[𝓝 z] v) :
    spatialDerivative u z.1 z.2 = spatialDerivative v z.1 z.2 :=
  space_fderiv_congr h

/-- The divergence depends only on the germ of the velocity. -/
theorem spatialDivergence_congr {u v : VelocityField} {z : SpaceTime}
    (h : u =ᶠ[𝓝 z] v) : spatialDivergence u z.1 z.2 = spatialDivergence v z.1 z.2 := by
  simp only [spatialDivergence, spatialDerivative_congr h]

/-- The advection term depends only on the germ of the velocity. -/
theorem advection_congr {u v : VelocityField} {z : SpaceTime}
    (h : u =ᶠ[𝓝 z] v) : advection u z.1 z.2 = advection v z.1 z.2 := by
  unfold advection
  rw [spatialDerivative_congr h]
  exact congrArg (spatialDerivative v z.1 z.2) h.self_of_nhds

/-- The pressure gradient depends only on the germ of the pressure. -/
theorem pressureGradient_congr {p q : PressureField} {z : SpaceTime}
    (h : p =ᶠ[𝓝 z] q) : pressureGradient p z.1 z.2 = pressureGradient q z.1 z.2 := by
  unfold pressureGradient
  rw [space_fderiv_congr h]

/-- The Laplacian depends only on the germ of the velocity. -/
theorem spatialLaplacian_congr {u v : VelocityField} {z : SpaceTime}
    (h : u =ᶠ[𝓝 z] v) : spatialLaplacian u z.1 z.2 = spatialLaplacian v z.1 z.2 := by
  unfold spatialLaplacian
  apply Finset.sum_congr rfl
  intro i _
  have hdir : (fun w ↦ spatialDerivative u w.1 w.2 (coordinateVector i)) =ᶠ[𝓝 z]
      (fun w ↦ spatialDerivative v w.1 w.2 (coordinateVector i)) := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [spatialDerivative_congr hw]
  exact congrArg (fun L : ℝ^3 →L[ℝ] ℝ^3 ↦ L (coordinateVector i))
    (space_fderiv_congr hdir)

/-- Local agreement of the two inputs implies agreement of their concrete
residual at the point, including the iterated spatial derivative. -/
theorem residual_congr {u v : VelocityField} {p q : PressureField} {z : SpaceTime}
    (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    navierStokesResidual u p z.1 z.2 = navierStokesResidual v q z.1 z.2 := by
  unfold navierStokesResidual
  rw [temporalDerivative_congr hu, advection_congr hu,
    spatialLaplacian_congr hu, pressureGradient_congr hp]

/-- Inputs with equal germs have residuals with equal germs. -/
theorem residual_eventuallyEq {u v : VelocityField} {p q : PressureField} {z : SpaceTime}
    (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    (fun w ↦ navierStokesResidual u p w.1 w.2) =ᶠ[𝓝 z]
      (fun w ↦ navierStokesResidual v q w.1 w.2) := by
  filter_upwards [hu.eventuallyEq_nhds, hp.eventuallyEq_nhds] with w huw hpw
  exact residual_congr huw hpw

/-- Inputs equal on an open set have residuals equal on it. -/
theorem residual_eqOn {u v : VelocityField} {p q : PressureField} {s : Set SpaceTime}
    (hs : IsOpen s) (hu : EqOn u v s) (hp : EqOn p q s) :
    EqOn (fun z ↦ navierStokesResidual u p z.1 z.2)
      (fun z ↦ navierStokesResidual v q z.1 z.2) s := by
  intro z hz
  apply residual_congr
  · filter_upwards [hs.mem_nhds hz] with w hw
    exact hu hw
  · filter_upwards [hs.mem_nhds hz] with w hw
    exact hp hw

/-- A local zero extension of velocity and pressure has zero residual. -/
theorem residual_eq_zero_of_eventually_zero {u : VelocityField} {p : PressureField}
    {z : SpaceTime} (hu : u =ᶠ[𝓝 z] (fun _ ↦ 0))
    (hp : p =ᶠ[𝓝 z] (fun _ ↦ 0)) : navierStokesResidual u p z.1 z.2 = 0 := by
  simpa only [zero_residual] using residual_congr hu hp

end

end NavierStokes.ResidualRegularity
