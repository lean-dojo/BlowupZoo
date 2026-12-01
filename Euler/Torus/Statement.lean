/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/Statement.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The statement of the torus Euler blowup

A solution of the Euler equations without a force on the torus (`IsEulerSolution`) is a smooth
periodic velocity and pressure on `[0, T)`, maximal if no solution extends it beyond `T`.
`TorusEuler.FiniteTimeSingularity` is the proposition that some smooth, periodic, odd,
divergence-free datum has a maximal solution with `‖curl u(t, 0)‖ → ∞` as `t ↑ T`, among the clauses
of `EulerSingularityWitness`. Other clauses keep the velocity bounded and give `u` and `∂ₜu` limits
away from the lattice. The definitions import only Mathlib, and `TorusEuler.finiteTimeSingularity`
in `Euler.Torus.FiniteTimeSingularity` proves the proposition.

## Motivation

What exactly is claimed when one says that a smooth solution of the Euler equations on the torus,
without a force, blows up in finite time? This module is the statement file of the library: the
definitions that the proposition `TorusEuler.FiniteTimeSingularity` (Theorem 1.1 of the paper)
unfolds to, with Mathlib as the only import. Question `euler-blowup` of the site.

## The idea

A field on the torus `ℝ³/ℤ³` is a field on `ℝ³` that is invariant under every integer translation
(`SpatiallyPeriodic`). A supremum over the torus is an essential supremum over the cube
`[-1/2, 1/2]³` (`torusLInf`). A solution (`IsEulerSolution`) is a velocity and a pressure that are
smooth on `[0, T) × ℝ³` and periodic, the pressure with mean zero, with
`∂ₜu + (u·∇)u + ∇p = 0` and `div u = 0` at every point; the time derivative is taken inside
`[0, T)`, so it is one-sided at `t = 0`. A solution is maximal (`IsMaximalEulerSolution`) when no
solution on a longer interval agrees with it on `[0, T)`. The singular points are the integer
lattice, the lifts of the origin of the torus. `HasOffOriginLimits` says that a field depending on
time converges as `t ↑ T`, with its spatial derivatives up to any given order, uniformly on every
compact set that avoids the lattice, to a limit that is as smooth near that set.

## Main results

* **definition** `TorusEuler.IsEulerSolution`: a smooth periodic solution of the Euler equations
  without a force on `[0, T)`, `T > 0`, with a pressure of mean zero.
* **definition** `TorusEuler.IsMaximalEulerSolution`: a solution with no smooth periodic
  continuation to any `[0, S)`, `S > T`.
* **definition** `TorusEuler.HasOffOriginLimits`: convergence as `t ↑ T` of all spatial
  derivatives up to each order, uniformly on compact sets away from the lattice.
* **definition** `TorusEuler.EulerSingularityWitness`: the conclusions of Theorem 1.1 for a datum
  `u₀`, a time `T` and a solution `(u, p)`: `u₀` is smooth, periodic, odd and divergence-free;
  `(u, p)` is a maximal solution with `u 0 = u₀`; `u t` is odd; the integrals over `[0, T)` of the
  sup norms of `∇u` and of `curl u` are infinite; the sup norm of `u` is bounded on `[0, T)`;
  `|curl u(t, 0)| → ∞` as `t ↑ T`; `u` and `∂ₜu` have limits away from the lattice.
* **definition** `TorusEuler.FiniteTimeSingularity`: the proposition that such `u₀`, `T`, `u`, `p`
  exist.
* **all** `TorusEuler.IsEulerSolution.contDiff_velocity_slice` and
  `TorusEuler.IsEulerSolution.hasDerivWithinAt_velocity`: every solution has smooth time slices
  and the time derivative that the momentum equation names.
* **one example** `TorusEuler.isEulerSolution_zero`: the flow at rest is a solution on every
  `[0, T)`, so the notion of solution has an instance.
* **lemma** `TorusEuler.terminalTime_neBot`: the filter of the limits `t ↑ T` is not trivial for
  `T > 0`, so the limit clauses of the theorem are not empty statements.

## Relations

From `open Filter MeasureTheory Set` to the end, the text of this file is the statement file of
the authors of the paper, with our name `FiniteTimeSingularity` for their proposition
`Theorem11`. `ComparatorChallenges/EulerTorus.lean` has the same
text with a placeholder proof, for Comparator. `TorusEuler.finiteTimeSingularity` in
`Euler.Torus.FiniteTimeSingularity` proves `FiniteTimeSingularity`. `Euler.Torus.Outline` derives
from it the statement about the datum alone, `TorusEuler.Breakdown`. The other two statements of
level 6 are
`ComparatorChallenges/Euler.lean` (no force, `ℝ³`) and `ComparatorChallenges/EulerBlowup.lean`
(with a force, `ℝ³`).

## What stays open

The statement gives no rate of blowup and says nothing about `ℝ³` or about data without the odd
symmetry. Uniqueness is not a clause of `FiniteTimeSingularity`: it is the separate theorem
`TorusEuler.IsEulerSolution.velocity_eq_on_common_interval`. The smooth extension through the
time `T` away from the lattice is the auxiliary theorem, not a clause here.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace TorusEuler

abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
abbrev Velocity := ℝ → Vec3 → Vec3
abbrev Pressure := ℝ → Vec3 → ℝ

def latticeVector (n : Fin 3 → ℤ) : Vec3 :=
  WithLp.toLp 2 (fun i => (n i : ℝ))

/-- Period-one functions in the three spatial coordinates descend to the flat torus. -/
def SpatiallyPeriodic {α : Type*} (f : Vec3 → α) : Prop :=
  ∀ (n : Fin 3 → ℤ) (x : Vec3), f (x + latticeVector n) = f x

def centeredCell : Set Vec3 :=
  {x | ∀ i, x i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)}

def offOrigin : Set Vec3 :=
  (range latticeVector)ᶜ

noncomputable def torusLInf {F : Type*} [NormedAddCommGroup F] (f : Vec3 → F) : ℝ≥0∞ :=
  eLpNormEssSup f (volume.restrict centeredCell)

noncomputable def divergence (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ v x (EuclideanSpace.single i 1)) i

noncomputable def curlOfDerivative (D : Vec3 →L[ℝ] Vec3) : Vec3 :=
  let D₀ := D (EuclideanSpace.single 0 1)
  let D₁ := D (EuclideanSpace.single 1 1)
  let D₂ := D (EuclideanSpace.single 2 1)
  WithLp.toLp 2 ![D₁ 2 - D₂ 1, D₂ 0 - D₀ 2, D₀ 1 - D₁ 0]

noncomputable def curl (v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  curlOfDerivative (fderiv ℝ v x)

noncomputable def timeDerivative (T : ℝ) (u : Velocity) (t : ℝ) (x : Vec3) : Vec3 :=
  derivWithin (fun r => u r x) (Ico 0 T) t

/-- Smooth Euler flow on the half-open time slab, with mean-zero pressure.
    Derivatives in time at zero are taken from within the slab. -/
structure IsEulerSolution (T : ℝ) (u : Velocity) (p : Pressure) : Prop where
  time_pos : 0 < T
  smooth_velocity : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ (univ : Set Vec3))
  smooth_pressure : ContDiffOn ℝ ∞ (Function.uncurry p) (Ico 0 T ×ˢ (univ : Set Vec3))
  periodic_velocity : ∀ t ∈ Ico 0 T, SpatiallyPeriodic (u t)
  periodic_pressure : ∀ t ∈ Ico 0 T, SpatiallyPeriodic (p t)
  mean_zero_pressure : ∀ t ∈ Ico 0 T, (∫ x in centeredCell, p t x) = 0
  momentum : ∀ t ∈ Ico 0 T, ∀ x,
    timeDerivative T u t x + fderiv ℝ (u t) x (u t x) + gradient (p t) x = 0
  incompressible : ∀ t ∈ Ico 0 T, ∀ x, divergence (u t) x = 0

theorem IsEulerSolution.contDiff_velocity_slice {T : ℝ} {u : Velocity} {p : Pressure}
    (h : IsEulerSolution T u p) {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (u t) := by
  rw [← contDiffOn_univ]
  exact h.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨ht, mem_univ x⟩)

theorem IsEulerSolution.hasDerivWithinAt_velocity {T : ℝ} {u : Velocity} {p : Pressure}
    (h : IsEulerSolution T u p) {t : ℝ} (ht : t ∈ Ico 0 T) (x : Vec3) :
    HasDerivWithinAt (fun r => u r x) (timeDerivative T u t x) (Ico 0 T) t := by
  have htraj : ContDiffOn ℝ ∞ (fun r => u r x) (Ico 0 T) :=
    h.smooth_velocity.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun r hr => ⟨hr, mem_univ x⟩)
  exact (htraj.differentiableOn (by simp) t ht).hasDerivWithinAt

theorem isEulerSolution_zero {T : ℝ} (hT : 0 < T) :
    IsEulerSolution T (fun _ _ => 0) (fun _ _ => 0) where
  time_pos := hT
  smooth_velocity := contDiffOn_const
  smooth_pressure := contDiffOn_const
  periodic_velocity := fun _ _ _ _ => rfl
  periodic_pressure := fun _ _ _ _ => rfl
  mean_zero_pressure := by simp
  momentum := by simp [timeDerivative]
  incompressible := by simp [divergence]

/-- For `T > 0` the filter `𝓝[Ico 0 T] T` of the limits `t ↑ T` is not the bottom filter. So the
limit clauses of `TorusEuler.EulerSingularityWitness` are not empty statements. -/
theorem terminalTime_neBot {T : ℝ} (hT : 0 < T) : NeBot (𝓝[Ico 0 T] T) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [closure_Ico hT.ne]
  exact ⟨hT.le, le_rfl⟩

/-- The velocity has no smooth Euler continuation to any longer time interval. -/
def IsMaximalEulerSolution (T : ℝ) (u : Velocity) (p : Pressure) : Prop :=
  IsEulerSolution T u p ∧
    ∀ S > T, ¬ ∃ (v : Velocity) (q : Pressure),
      IsEulerSolution S v q ∧ ∀ t ∈ Ico 0 T, v t = u t

/-- Convergence of the ambient spatial jets on compact subsets of the punctured lift. -/
def HasOffOriginLimits (T : ℝ) (f : Velocity) : Prop :=
  ∀ K : Set Vec3, IsCompact K → K ⊆ offOrigin → ∀ m : ℕ,
    ∃ (U : Set Vec3) (g : Vec3 → Vec3),
      IsOpen U ∧ K ⊆ U ∧ U ⊆ offOrigin ∧ ContDiffOn ℝ m g U ∧
        ∀ j ≤ m, TendstoUniformlyOn
          (fun t => iteratedFDeriv ℝ j (f t)) (iteratedFDeriv ℝ j g) (𝓝[Ico 0 T] T) K

/-- The conclusions of Theorem 1.1 for a given Euler solution and initial datum. -/
def EulerSingularityWitness (u₀ : Vec3 → Vec3) (T : ℝ) (u : Velocity) (p : Pressure) : Prop :=
    ContDiff ℝ ∞ u₀ ∧ SpatiallyPeriodic u₀ ∧ Function.Odd u₀ ∧
    (∀ x, divergence u₀ x = 0) ∧
    IsMaximalEulerSolution T u p ∧
    u 0 = u₀ ∧
    (∀ t ∈ Ico 0 T, Function.Odd (u t)) ∧
    (∫⁻ t in Ico 0 T, torusLInf (fderiv ℝ (u t))) = ⊤ ∧
    (∫⁻ t in Ico 0 T, torusLInf (curl (u t))) = ⊤ ∧
    (∃ C : ℝ, ∀ t ∈ Ico 0 T, torusLInf (u t) ≤ ENNReal.ofReal C) ∧
    Tendsto (fun t => ‖curl (u t) 0‖) (𝓝[Ico 0 T] T) atTop ∧
    HasOffOriginLimits T u ∧ HasOffOriginLimits T (timeDerivative T u)

/-- The proposition of frozen Theorem 1.1 (label cc:target:unforced). -/
def FiniteTimeSingularity : Prop :=
  ∃ (u₀ : Vec3 → Vec3) (T : ℝ) (u : Velocity) (p : Pressure), EulerSingularityWitness u₀ T u p

end TorusEuler
