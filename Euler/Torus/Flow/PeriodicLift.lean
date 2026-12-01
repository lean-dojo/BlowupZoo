/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PeriodicLift.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Statement

/-!
# The centered cell and the lattice in the lift of the torus

Fields on the torus are periodic fields on `ℝ³` here, with the centered cell `[-1/2, 1/2]³` as
fundamental cell and the lattice `ℤ³` as the lifts of the origin. The cell is compact
(`TorusEuler.isCompact_centeredCell`) and every point has a translate by a lattice vector in it
(`TorusEuler.exists_sub_latticeVector_mem_centeredCell`), which bounds every continuous periodic
function. The lattice is closed, so its complement `TorusEuler.offOrigin` is open
(`TorusEuler.isOpen_offOrigin`). `Euler.Torus.Flow.TorusLabelFlow` uses the first two facts for the
Lipschitz constant of a periodic velocity.

## Motivation

How do the fundamental cell and the singular point of the torus look in `ℝ³`? The paper
represents `𝕋³` by the centered cube `[-1/2, 1/2]³` with opposite faces identified (Section 1),
and Theorem 1.1 speaks of compact sets `K ⊂ 𝕋³ ∖ {0}`. In Lean a field on the torus is a
periodic field on `ℝ³`, the cube is `centeredCell`, and the complement of the origin is
`offOrigin`, the complement of the lattice `ℤ³`. This module proves the facts of topology that
make this representation usable: the cell is compact, every point has a translate by a lattice
vector in the cell, and the lattice is closed. With them a continuous periodic function is
bounded, which the flow of a periodic velocity needs at once, and the sets `K` of the theorem
are compact subsets of an open set, which the limits away from the origin (Proposition 8.4)
need.

## The idea

The cell is the image of a product of three compact intervals. Subtracting from each coordinate
`x_i` the integer `⌊x_i + 1/2⌋` moves a point into the cell. The lattice is the set of points
whose three coordinates are integers, an intersection of three closed sets.

## Main results

* **lemma** `TorusEuler.isCompact_centeredCell`: the cell `[-1/2, 1/2]³` is compact.
* **lemma** `TorusEuler.exists_sub_latticeVector_mem_centeredCell`: for every `x ∈ ℝ³` there is
  `n ∈ ℤ³` such that `x - n` lies in the cell.
* **lemma** `TorusEuler.closure_interior_centeredCell`: the cell is the closure of its interior.
* **lemma** `TorusEuler.isClosed_range_latticeVector` and `TorusEuler.isOpen_offOrigin`: the
  lattice `ℤ³` is closed in `ℝ³`, and its complement is open.
* **lemma** `TorusEuler.latticeVector_add`: the lattice vector of a sum of integer triples is
  the sum of the lattice vectors.

## Relations

The sets `TorusEuler.centeredCell` and `TorusEuler.offOrigin` and the map
`TorusEuler.latticeVector` are definitions of `Euler.Torus.Statement`. Compactness of the cell
and the representative in the cell are used wherever a continuous periodic function is bounded
on `ℝ³`, first in `TorusEuler.exists_lipschitzWith_of_contDiffOn_periodic`
(`Euler.Torus.Flow.TorusLabelFlow`) and then in the folders `Fourier`, `Hierarchy`, `Launch`,
`Limit`, `Paper` and `Terminal`. That `offOrigin` is open is used for the limits away from the
lattice (`Euler.Torus.Limit.OffOriginLimits`, `Euler.Torus.Limit.InductiveStages`)
and for the extension of the auxiliary theorem (`Euler.Torus.Terminal.SeeleyExtension`).

## What stays open

No quotient space is formed here: periodic functions on `ℝ³` stand for functions on the torus,
as in the statement of the theorem. The modules on Fourier series pass to Mathlib's torus by
the map `TorusEuler.toUnitTorus` (`Euler.Torus.Fourier.TorusFourier`).
-/

@[expose] public section

open Set

namespace TorusEuler

/-- The centered cell `[-1/2, 1/2]³` is compact. Together with
`exists_sub_latticeVector_mem_centeredCell` this bounds every continuous periodic function on
`ℝ³` by its maximum over the cell, which is how the library obtains Lipschitz constants and
bounds for periodic velocities. The cell is the image of a product of three compact intervals
under a continuous map. -/
theorem isCompact_centeredCell : IsCompact centeredCell := by
  let box : Set (Fin 3 → ℝ) := pi univ fun _ => Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have himage : WithLp.toLp 2 '' box = centeredCell := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (mem_univ i)
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
  rw [← himage]
  exact hbox.image (PiLp.continuous_toLp 2 fun _ => ℝ)

/-- The centered cell is the closure of its interior. So a closed condition, such as a bound
or an identity between continuous functions, that holds on the open cube `(-1/2, 1/2)³` holds on
the whole cell. `Euler.Torus.Hierarchy.PrimaryPressureCenter` and
`Euler.Torus.Hierarchy.PhysicalHierarchyProfileBounds` use it in this way. The cell is convex
and contains a ball around the origin. -/
theorem closure_interior_centeredCell : closure (interior centeredCell) = centeredCell := by
  have hconv : Convex ℝ centeredCell := by
    have heq : centeredCell = ⋂ i : Fin 3, (fun x : Vec3 => x i) ⁻¹' Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      ext x
      simp [centeredCell]
    rw [heq]
    exact convex_iInter fun i => (convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  have hz : (0 : Vec3) ∈ interior centeredCell := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Vec3) (show 0 < 1 / 2 by norm_num))
    intro x hx i
    have hnorm : ‖x‖ < (1 : ℝ) / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact abs_le.mp ((PiLp.norm_apply_le x i).trans hnorm.le)
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨0, hz⟩,
    isCompact_centeredCell.isClosed.closure_eq]

/-- Every point of the lift has a representative in the centered cell: for every `x` there is
an integer triple `n` such that `x - latticeVector n` lies in `centeredCell`. With the
compactness of the cell this bounds every continuous periodic function on `ℝ³`. The triple is
`n i = ⌊x i + 1/2⌋`. -/
theorem exists_sub_latticeVector_mem_centeredCell (x : Vec3) :
    ∃ n : Fin 3 → ℤ, x - latticeVector n ∈ centeredCell := by
  refine ⟨fun i => ⌊x i + 1 / 2⌋, fun i => ?_⟩
  change -(1 / 2 : ℝ) ≤ x i - (⌊x i + 1 / 2⌋ : ℤ) ∧
    x i - (⌊x i + 1 / 2⌋ : ℤ) ≤ 1 / 2
  exact ⟨by linarith [Int.floor_le (x i + 1 / 2)],
    by linarith [Int.lt_floor_add_one (x i + 1 / 2)]⟩

/-- The lattice vector of a sum of integer frequencies is the sum of their lattice vectors.
With the triangle inequality this bounds the frequencies of a product of two band-limited
fields, in `Euler.Torus.Induction.ParentVelocityEstimates`. The identity holds in each
coordinate. -/
theorem latticeVector_add (k l : Fin 3 → ℤ) :
    latticeVector (k + l) = latticeVector k + latticeVector l := by
  apply PiLp.ext
  intro i
  exact Int.cast_add (k i) (l i)

/-- The lattice `ℤ³`, the set of the lifts of the origin of the torus, is closed in `ℝ³`. So its
complement `offOrigin` is open, and a point of the lattice nearest to a given point exists. The
lattice is the set of points whose three coordinates are integers, and the integers are closed
in `ℝ`. -/
theorem isClosed_range_latticeVector : IsClosed (range latticeVector) := by
  have hrange : range latticeVector =
      ⋂ i : Fin 3, (fun x : Vec3 => x i) ⁻¹' range (Int.cast : ℤ → ℝ) := by
    ext x
    rw [mem_iInter]
    constructor
    · rintro ⟨n, rfl⟩ i
      exact ⟨n i, rfl⟩
    · intro hx
      choose n hn using hx
      refine ⟨n, ?_⟩
      exact PiLp.ext fun i => hn i
  rw [hrange]
  exact isClosed_iInter fun i =>
    Real.isClosed_range_intCast.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) i)

/-- The set `offOrigin = ℝ³ ∖ ℤ³`, the lift of the torus without its origin, is open. The
compact sets of Theorem 1.1 on which the solution converges at the blowup time are compact
subsets of this open set, and the smooth limits are defined on open neighborhoods inside it. It
is the complement of the closed lattice. -/
theorem isOpen_offOrigin : IsOpen offOrigin :=
  isClosed_range_latticeVector.isOpen_compl

end TorusEuler
