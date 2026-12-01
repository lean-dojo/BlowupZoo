/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhysicalWaveEnvelopeSupport.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.LabelFlowGeometry
public import Euler.Torus.Flow.PeriodicLift
public import Euler.Torus.Flow.WaveDivergence
public import Euler.Torus.Launch.ActivationProfiles
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Where a wave lives: the transported support of the envelope

The periodic envelope of radius `ℓ` vanishes at labels farther than `2 ℓ` from the lattice `ℤ³`. By
`TorusEuler.IsLabelFlowOn.exists_lattice_dist_le_inv_of_inverse_mem_periodicEnvelope_tsupport`, for
the flow of an odd periodic `C²` velocity with Jacobian at most `D`, a point whose label lies in the
support is within `1 / μ` of the lattice, if `2 ≤ μ ≤ D` and `ℓ ≤ D⁻³`. The flow fixes every lattice
point and is Lipschitz with the constant `D`, so the distance is at most `2 D ℓ`.
`Euler.Torus.Induction.PhysicalApproximation` applies this to the oscillation of a stage.

## Motivation

How far from the origin can the oscillatory part of a new wave reach? Theorem 7.1 of the paper
asserts that the oscillation `O_j` of the step `j` is supported, at each time, in the ball of
radius `1 / λ_{j-1}` about the origin. The reason is geometric. The leading wave and the
oscillatory corrections vanish outside the transported support of the envelope
`g(a) = χ(|a| / ℓ_*)` (Subsection 3.1), the envelope vanishes for `|a| ≥ 2 ℓ_*` with
`ℓ_* ≤ D⁻³` (Subsection 5.1), and the flow of the parent fixes the origin and has a Jacobian of
norm at most `D`. This module proves the confinement in the lift `ℝ³`: a point whose label lies
in the closed support of the periodic envelope is within the distance `1 / μ` of the lattice
`ℤ³`, for every `μ` with `2 ≤ μ ≤ D`. Because the supports of the waves shrink to the origin,
the limit solution is smooth away from it up to the blowup time (Proposition 8.4).

## The idea

The periodic envelope vanishes at a point unless the representative of the point in the
centered cell has length less than `2 ℓ`, so its closed support stays within the distance `2 ℓ`
of the lattice. The flow of an odd velocity fixes the origin, and by periodicity it fixes every
lattice point. If its Jacobian is at most `D`, the flow is Lipschitz with the constant `D`, so
it moves a label that is within `2 ℓ` of a lattice point `n` to a position within `2 D ℓ` of
`n`. With `ℓ ≤ D⁻³` and `2 ≤ μ ≤ D` this is at most `2 / D² ≤ 1 / μ`.

## Main results

* **family** `TorusEuler.exists_lattice_dist_le_of_mem_periodicEnvelope_tsupport`: for every
  radius `ℓ > 0`, every point of the closed support of the periodic radial envelope of radius
  `ℓ` is within the distance `2 ℓ` of a lattice point.
* **all**
  `TorusEuler.IsLabelFlowOn.exists_lattice_dist_le_of_inverse_mem_periodicEnvelope_tsupport`:
  for every flow `X` on `[0, T]`, `T > 0`, of a velocity that is `C²`, periodic and odd, every
  `t ∈ [0, T]` and every `D ≥ 0` that bounds the Jacobian of `X 0 t` at all labels: if the label
  `X t 0 x` of a point `x` lies in that support, then `x` is within `D · 2 ℓ` of a lattice point.
* **all**
  `TorusEuler.IsLabelFlowOn.exists_lattice_dist_le_inv_of_inverse_mem_periodicEnvelope_tsupport`:
  if in addition `2 ≤ μ ≤ D` and `ℓ ≤ D⁻³`, then `x` is within `1 / μ` of a lattice point.

## Relations

The envelope is `TorusEuler.radialEnvelope` (`Euler.Torus.Launch.ActivationProfiles`), made
periodic by `TorusEuler.periodizeCentered` (`Euler.Torus.Flow.WaveDivergence`). The flow
statements use that an odd periodic velocity has an odd flow that commutes with lattice
translations, `TorusEuler.IsLabelFlowOn.odd` and `TorusEuler.IsLabelFlowOn.add_latticeVector`
(`Euler.Torus.Flow.TorusLabelFlow`), and that the lattice is closed,
`TorusEuler.isClosed_range_latticeVector` (`Euler.Torus.Flow.PeriodicLift`).
`TorusEuler.InductiveEulerStage.OnSlab.physicalApproximation_oscillation_support`
(`Euler.Torus.Induction.PhysicalApproximation`) applies the last statement, with `μ` the
frequency of the parent, to the oscillation of a stage. This is the support clause of
Theorem 7.1. The first statement is also used in `Euler.Torus.Hierarchy.TransverseBudgets`.

## What stays open

That the oscillatory fields vanish where the envelope vanishes is not proved here but in
`TorusEuler.HierarchyTwistedProfile.construct_support_and_tail`
(`Euler.Torus.Hierarchy.SupportPropagation`). The bound `D` for the Jacobian and the choices
`ℓ ≤ D⁻³` and `μ ≤ D` are hypotheses, which the stages of the induction supply. The distance is
measured to the lattice in `ℝ³`, which is the distance to the origin on the torus.
-/

@[expose] public section

open Set
open scoped ContDiff NNReal

namespace TorusEuler

/-- The closed support of the periodic radial envelope lies in the union
of the closed radius-`2 * ℓ` balls around the lattice: for `ℓ > 0`, every point `a` of the closed
support of `periodizeCentered (radialEnvelope ℓ)` has a lattice point within the distance
`2 * ℓ`. The envelope localizes a wave in the labels, and this is the first step in confining
the wave near the origin. The periodic envelope vanishes unless the representative in the
centered cell has length less than `2 * ℓ`, and the set of points within `2 * ℓ` of the lattice
is closed. -/
theorem exists_lattice_dist_le_of_mem_periodicEnvelope_tsupport {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a : Vec3} (ha : a ∈ tsupport (periodizeCentered (radialEnvelope ℓ))) :
    ∃ n : Fin 3 → ℤ, dist (latticeVector n) a ≤ 2 * ℓ := by
  let L : Set Vec3 := range latticeVector
  let S : Set Vec3 := {y | Metric.infDist y L ≤ 2 * ℓ}
  have hs : IsClosed S := isClosed_Iic.preimage (Metric.continuous_infDist_pt L)
  have hsub : Function.support (periodizeCentered (radialEnvelope ℓ)) ⊆ S := by
    intro y hy
    let n : Fin 3 → ℤ := fun i => ⌊y i + 1 / 2⌋
    have hy' : radialEnvelope ℓ (centeredLabel y) ≠ 0 := hy
    have hcenter : centeredLabel y = y - latticeVector n := by
      apply PiLp.ext
      intro i
      change Int.fract (y i + 1 / 2) - 1 / 2 = y i - (⌊y i + 1 / 2⌋ : ℤ)
      rw [Int.fract]
      ring
    have hrad : ‖centeredLabel y‖ ≤ 2 * ℓ :=
      (lt_of_not_ge (fun h => hy' (radialEnvelope_eq_zero hℓ h))).le
    change Metric.infDist y L ≤ 2 * ℓ
    refine (Metric.infDist_le_dist_of_mem (s := L) (mem_range_self n)).trans ?_
    rw [dist_eq_norm, ← hcenter]
    exact hrad
  have ha' : Metric.infDist a L ≤ 2 * ℓ := closure_minimal hsub hs ha
  obtain ⟨_, ⟨n, rfl⟩, hdist⟩ := isClosed_range_latticeVector.exists_infDist_eq_dist
    (range_nonempty latticeVector) a
  exact ⟨n, by rw [dist_comm, ← hdist]; exact ha'⟩

/-- If the inverse label lies in the periodic envelope support, the
Eulerian point is at most `2 * D * ℓ` from a lattice point. Let `X` be a flow on `[0, T]`,
`T > 0`, of a velocity that is `C²`, periodic and odd, let `t ∈ [0, T]` and `ℓ > 0`, and let
`D ≥ 0` bound the norm of the Jacobian of `X 0 t` at every label. If the label `X t 0 x` of a
point `x` lies in the closed support of the periodic radial envelope of radius `ℓ`, then some
lattice point is within the distance `D * (2 * ℓ)` of `x`. This transports the support of the
envelope from labels to positions. The flow of an odd periodic velocity fixes every lattice
point and is Lipschitz with the constant `D`. -/
theorem IsLabelFlowOn.exists_lattice_dist_le_of_inverse_mem_periodicEnvelope_tsupport
    {U : Velocity} {X : ℝ → Velocity} {T t D ℓ : ℝ} (hT : 0 < T)
    (hX : IsLabelFlowOn U X (Icc 0 T)) (hℓ : 0 < ℓ)
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hUper : ∀ s ∈ Icc 0 T, SpatiallyPeriodic (U s))
    (hUodd : ∀ s ∈ Icc 0 T, Function.Odd (U s))
    (ht : t ∈ Icc 0 T) (hD : 0 ≤ D) (hF : ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D)
    {x : Vec3} (hx : X t 0 x ∈ tsupport (periodizeCentered (radialEnvelope ℓ))) :
    ∃ n : Fin 3 → ℤ, dist (latticeVector n) x ≤ D * (2 * ℓ) := by
  obtain ⟨n, hn⟩ := exists_lattice_dist_le_of_mem_periodicEnvelope_tsupport hℓ hx
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by norm_num)) hUper
  let D₀ : ℝ≥0 := ⟨D, hD⟩
  have hLip : LipschitzWith D₀ (X 0 t) :=
    lipschitzWith_of_nnNorm_fderiv_le (hX.differentiableAt_transition hT hU hUper h0 ht)
      (fun a => by exact_mod_cast hF a)
  have hfix : X 0 t (0 : Vec3) = 0 := by
    have h := (hX.odd hK hUodd h0 ht) (0 : Vec3)
    rw [neg_zero] at h
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : Vec3 => z i) h
    simp only [PiLp.neg_apply] at hi
    rw [PiLp.zero_apply]
    linarith
  have hfixn : X 0 t (latticeVector n) = latticeVector n := by
    simpa only [zero_add, hfix] using hX.add_latticeVector hK hUper h0 ht n 0
  have hInv : X 0 t (X t 0 x) = x := (hX.inverse hK h0 ht).2 x
  refine ⟨n, ?_⟩
  calc
    dist (latticeVector n) x = dist (X 0 t (latticeVector n)) (X 0 t (X t 0 x)) := by rw [hfixn, hInv]
    _ ≤ D * dist (latticeVector n) (X t 0 x) := hLip.dist_le_mul _ _
    _ ≤ D * (2 * ℓ) := mul_le_mul_of_nonneg_left hn hD

/-- The chosen negative-power radius confines the physical envelope to
the required inverse-parent-frequency distance from the lattice. Under the hypotheses of
`IsLabelFlowOn.exists_lattice_dist_le_of_inverse_mem_periodicEnvelope_tsupport`, if in addition
`2 ≤ μ ≤ D` and `ℓ ≤ 1 / D ^ 3`, then a point `x` whose label `X t 0 x` lies in the closed
support of the periodic radial envelope of radius `ℓ` is within the distance `1 / μ` of a
lattice point. With `μ` the frequency of the parent this is the support clause of Theorem 7.1
of the paper, which `InductiveEulerStage.OnSlab.physicalApproximation_oscillation_support`
derives from it. The distance is at most `D * (2 / D ^ 3) = 2 / D ^ 2 ≤ 1 / μ`. -/
theorem IsLabelFlowOn.exists_lattice_dist_le_inv_of_inverse_mem_periodicEnvelope_tsupport
    {U : Velocity} {X : ℝ → Velocity} {T t D ℓ μ : ℝ} (hT : 0 < T)
    (hX : IsLabelFlowOn U X (Icc 0 T)) (hℓ : 0 < ℓ)
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hUper : ∀ s ∈ Icc 0 T, SpatiallyPeriodic (U s))
    (hUodd : ∀ s ∈ Icc 0 T, Function.Odd (U s))
    (ht : t ∈ Icc 0 T) (hμ : 2 ≤ μ) (hμD : μ ≤ D) (hell : ℓ ≤ (D ^ (3 : ℕ))⁻¹)
    (hF : ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D)
    {x : Vec3} (hx : X t 0 x ∈ tsupport (periodizeCentered (radialEnvelope ℓ))) :
    ∃ n : Fin 3 → ℤ, dist (latticeVector n) x ≤ μ⁻¹ := by
  have hμpos : 0 < μ := zero_lt_two.trans_le hμ
  have hDpos : 0 < D := hμpos.trans_le hμD
  obtain ⟨n, hn⟩ := hX.exists_lattice_dist_le_of_inverse_mem_periodicEnvelope_tsupport
    hT hℓ hU hUper hUodd ht hDpos.le hF hx
  refine ⟨n, hn.trans ?_⟩
  calc
    _ ≤ D * (2 * (D ^ (3 : ℕ))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hell zero_le_two) hDpos.le
    _ = 2 / D ^ (2 : ℕ) := by field_simp
    _ ≤ μ⁻¹ := by
      rw [← one_div μ]
      apply (div_le_div_iff₀ (pow_pos hDpos _) hμpos).2
      simpa only [one_mul, pow_two] using mul_le_mul (hμ.trans hμD) hμD hμpos.le hDpos.le

end TorusEuler
