/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Blowup.LiftSolution
public import EulerBlowup.Boundary.LocalTheory.WellPosednessUniqueness
public import EulerBlowup.Boundary.LocalTheory.HalfPlaneTransport
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.FDeriv.Laplacian.Congruence

/-!
# Uniqueness of the solution in the cylinder

## Motivation

Theorem 2 of Part I speaks of "the solution of the 3D Euler equations", and Theorem 5 ends with
"the corresponding solution to the physical equations (6.2)-(6.4) blows up". Is the classical
solution in the cylinder from the data of the theorems the only one? Part I proves the local
theory near the wall only, for the system (6.7) in the wall coordinates, so the question is
asked in the class of the solutions in the cylinder whose supports stay near the wall point
(`HasCylinderSupportsOn`: on every compact interval of times below one radius `ρ < 1/16`) and
whose angular vorticity is odd in `z` (`IsAxiallyOddOn`), the class of the lift of the solution
near the wall.

## The idea

Descend to the wall system. In the wall coordinates `x = (z, 1 - r)` the fields of a solution of
the class, cut off by a smooth bump `χ` that is one on the disc of radius `1/16` and zero beyond
`1/8`, give the vorticity `χ ω^θ / r`, the angular momentum `χ r u^θ`, the temperature, its
square, and the stream function, the odd part in `z` of the stream function of the cylinder.
Near the wall point these are the fields of the cylinder in the wall chart, so they solve the
equations of (6.7) there; away from it the swirl and the angular vorticity vanish, so the cut
fields vanish there and the equations hold trivially.
The descent therefore solves the physical system near the wall with supports below `1/16`
(`isWallSolutionOn_descentFields`, `hasWallSupportsOn_descentFields`).

For two solutions of the class from the same data the descended vorticities agree on the closed
upper half-plane (`IsWallSolutionOn.eq_of_hasWallSupportsOn`). The descended momenta are then
transported by the same velocity, the wall law of the common vorticity, from the same data, so
they agree too (`HalfPlaneSystem.IsSolutionOn.eq_of_transport`). Near the wall the descended
fields are the fields of the cylinder; away from it the swirls and the angular vorticities of
both solutions vanish; the period carries
the equalities to the whole closed strip, and the stream functions agree by the uniqueness of
the stream function of the cylinder (`IsStreamFunction.eqOn`).

## Main results

* `IsClassicalAxisymmetricSolutionOn.isUniqueCylinderSolution`: **all** classical solutions on
  `[0, T)` of the class are `IsUniqueCylinderSolution` for their data: every solution of the
  class from the same data has the same swirl, angular vorticity and stream function on the
  closed strip at every common time.
* `isWallSolutionOn_descentFields`, `hasWallSupportsOn_descentFields`: the descent of a solution
  of the class solves the physical system near the wall with supports below `1/16`.
* `isStreamFunction_oddStream`: the odd part in `z` of a stream function of an angular vorticity
  odd in `z` is a stream function of it.

## Relations

The equations of (6.7) in the wall coordinates are `IsWallSolutionOn`
(`Interfaces/WellPosedness.lean`), its uniqueness `IsWallSolutionOn.eq_of_hasWallSupportsOn`
(`LocalTheory/WellPosednessUniqueness.lean`),
the stream of the cell from a stream of the cylinder `isRescaledStream_of_isStreamFunction`, and
the transport lemma `HalfPlaneSystem.IsSolutionOn.eq_of_transport`
(`LocalTheory/HalfPlaneTransport.lean`). The descent is the converse of the lift
`exists_axisymmetricFields` (`Blowup/LiftSolution.lean`), whose solution is in the class
(`liftFields_hasCylinderSupportsOn`, `liftFields_isAxiallyOddOn`). `Blowup/Physical.lean` uses
`IsClassicalAxisymmetricSolutionOn.isUniqueCylinderSolution` for the uniqueness clause of
`BlowsUpInCylinder`, and so of `FiniteTimeBlowup` (Theorem 2) and of the last sentence of
Theorem 5.

## What stays open

Uniqueness is in the class of `HasCylinderSupportsOn` and `IsAxiallyOddOn`. Uniqueness among all
classical solutions in the cylinder would need a local theory in the whole cylinder, near the
axis included, which Part I does not give.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Euler.Cylinder PDE.Common EuclideanSpace Boussinesq Boussinesq.BoundaryBlowup
open Boussinesq.HalfPlane (lifeSpan)
open PDE (laplacian advectiveDerivative partialDeriv_congr_nhds)
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

/-! ### The stream function of a classical solution -/

/-- At every time the stream function of a classical solution is a stream function of the
cylinder with period `2` for its angular vorticity. -/
theorem IsClassicalAxisymmetricSolutionOn.isStreamFunction {F : AxisymmetricFields}
    {times : Set ℝ} (h : IsClassicalAxisymmetricSolutionOn F times) {t : ℝ} (ht : t ∈ times) :
    IsStreamFunction 2 (fun p ↦ F.vorticity p t) (fun p ↦ F.stream p t) := by
  have h3 := h.regularity.2.2 t ht
  refine ⟨fun x _ ↦ (h3.of_le (by norm_num)).contDiffAt, h3.continuous.continuousOn,
    fun x hx ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun x ↦ (h.periodic x t ht).2.2⟩
  · have he := h.stream_equation x hx t ht
    rw [streamOperator]
    linarith
  · exact h.stream_boundary _ t ht (Or.inr (by simp [meridianPoint]))
  · exact h.stream_boundary _ t ht (Or.inl (by simp [meridianPoint]))

/-- The odd part `(φ(r, z) - φ(r, -z)) / 2` of a function in `z`. -/
noncomputable def oddStream (φ : ℝ^2 → ℝ) (p : ℝ^2) : ℝ :=
  (φ p - φ (axialReflection p)) / 2

/-- The odd part is odd in `z` on the whole plane. -/
theorem oddStream_axialReflection (φ : ℝ^2 → ℝ) (p : ℝ^2) :
    oddStream φ (axialReflection p) = -oddStream φ p := by
  simp only [oddStream, axialReflection, coordinateReflection_involutive 1 p]
  ring

/-- The odd part of a `Cⁿ` function is `Cⁿ`. -/
theorem contDiff_oddStream {φ : ℝ^2 → ℝ} {n : ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (oddStream φ) :=
  (hφ.sub (hφ.comp (contDiff_coordinateReflection 1 n))).div_const _

/-- The odd part of a function of period `L` in `z` has period `L`. -/
theorem oddStream_axialTranslate {φ : ℝ^2 → ℝ} {L : ℝ} (hφ : ∀ x, φ (axialTranslate L x) = φ x)
    (x : ℝ^2) : oddStream φ (axialTranslate L x) = oddStream φ x := by
  have hr : φ (axialTranslate (-L) (axialReflection x)) = φ (axialReflection x) := by
    rw [← hφ (axialTranslate (-L) (axialReflection x))]
    congr 1
    ext i
    fin_cases i <;> simp [axialTranslate]
  simp only [oddStream, axialReflection_axialTranslate, hφ, hr]

/-- A stream function of an angular vorticity odd in `z` is its own odd part on the closed
strip. -/
theorem eqOn_oddStream {L : ℝ} (hL : 0 < L) {ω φ : ℝ^2 → ℝ}
    (h : IsStreamFunction L ω φ)
    (hω : ∀ ⦃x : ℝ^2⦄, x ∈ meridianDomain → ω (axialReflection x) = -ω x) :
    EqOn (oddStream φ) φ closedMeridianStrip := fun x hx ↦ by
  simp only [oddStream, h.odd hL hω hx]
  ring

/-- **The odd part is a stream function**, for an angular vorticity odd in `z`. -/
theorem isStreamFunction_oddStream {L : ℝ} (hL : 0 < L) {ω φ : ℝ^2 → ℝ}
    (h : IsStreamFunction L ω φ)
    (hω : ∀ ⦃x : ℝ^2⦄, x ∈ meridianDomain → ω (axialReflection x) = -ω x) :
    IsStreamFunction L ω (oddStream φ) := by
  have he := eqOn_oddStream hL h hω
  have hev : ∀ ⦃x : ℝ^2⦄, x ∈ meridianDomain → oddStream φ =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [isOpen_meridianDomain.mem_nhds hx] with y hy
    exact he (meridianDomain_subset_closedMeridianStrip hy)
  refine ⟨fun x hx ↦ (h.contDiffAt hx).congr_of_eventuallyEq (hev hx),
    h.continuousOn.congr he, fun x hx ↦ ?_, fun z ↦ ?_, fun z ↦ ?_,
    oddStream_axialTranslate h.periodic⟩
  · rw [← h.equation hx, streamOperator, streamOperator,
      EuclideanLaplacian.laplacian_congr_nhds (hev hx), partialDeriv_congr_nhds 0 (hev hx),
      (hev hx).eq_of_nhds]
  · rw [he (by simp [closedMeridianStrip, meridianPoint]), h.axis]
  · rw [he (by simp [closedMeridianStrip, meridianPoint]), h.wall]

/-! ### The descent to the wall system -/

/-- The cutoff of the descent: one on the closed disc of radius `1/16` about the wall point, zero
outside the disc of radius `1/8`. -/
def descentCutoff : ContDiffBump (0 : ℝ^2) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

/-- The weight `χ(x) / (1 - y)` of the descended vorticity `ω = ω^θ / r`. -/
def descentWeight (x : ℝ^2) : ℝ :=
  descentCutoff x / (1 - x 1)

/-- The descended angular momentum `χ(x) (r u^θ)(1 - y, x)`. -/
def descentMomentum (F : AxisymmetricFields) (x : ℝ^2) (t : ℝ) : ℝ :=
  descentCutoff x * F.angularMomentum t (wallChartInverse 0 x)

/-- **The descent of axisymmetric fields to the wall system**: in the wall coordinates
`x = (z, 1 - r)` the vorticity `χ ω^θ / r`, the temperature `(χ r u^θ)²` and the odd part in `z`
of the stream function. -/
def descentFields (F : AxisymmetricFields) : VorticityStreamFields where
  vorticity x t := descentWeight x * F.vorticity (wallChartInverse 0 x) t
  temperature x t := descentMomentum F x t ^ 2
  streamFunction x t := oddStream (fun p ↦ F.stream p t) (wallChartInverse 0 x)

/-- At the scale one the physical point is the inverse wall chart with no shift. -/
theorem physicalPoint_one : physicalPoint 1 = wallChartInverse 0 := by
  funext x
  ext i
  fin_cases i <;> simp [physicalPoint, wallChartInverse]

/-- The cutoff vanishes outside the disc of radius `1/8`. -/
theorem descentCutoff_eq_zero {x : ℝ^2} (hx : 1 / 8 ≤ ‖x‖) : descentCutoff x = 0 :=
  descentCutoff.zero_of_le_dist (by rw [dist_zero_right]; exact hx)

/-- The cutoff is one on the closed disc of radius `1/16`. -/
theorem descentCutoff_eq_one {x : ℝ^2} (hx : ‖x‖ ≤ 1 / 16) : descentCutoff x = 1 :=
  descentCutoff.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)

/-- The weight `χ(x) / (1 - y)` is smooth: near a point of the disc of radius `1` the denominator
does not vanish, and beyond the disc of radius `1/8` the weight is zero. -/
theorem contDiff_descentWeight : ContDiff ℝ (⊤ : ℕ∞) descentWeight := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1
  · have h1 : 1 - x 1 ≠ 0 := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs] at this
      have := le_abs_self (x 1)
      intro h0
      linarith
    exact descentCutoff.contDiff.contDiffAt.div
      (contDiffAt_const.sub (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.contDiffAt)
      h1
  · have hU : IsOpen {y : ℝ^2 | (1 / 8 : ℝ) < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hev : descentWeight =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds (show (1 / 8 : ℝ) < ‖x‖ by linarith)] with y hy
      simp only [descentWeight, descentCutoff_eq_zero (le_of_lt hy), zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The supports in the wall chart: at the times up to `t₀` the swirl and the vorticity vanish at
the meridian point `(1 - y, x)` of every wall point `x` of the closed cell at distance at least
`ρ < 1/16` from the wall point. -/
theorem HasCylinderSupportsOn.eq_zero_wallChartInverse {F : AxisymmetricFields}
    {times : Set ℝ} (hs : HasCylinderSupportsOn F times) {t₀ : ℝ} (ht₀ : t₀ ∈ times) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 16 ∧ ∀ t ∈ times, t ≤ t₀ → ∀ x : ℝ^2, 0 ≤ x 1 → x 1 ≤ 1 →
      |x 0| ≤ 1 → ρ ≤ ‖x‖ →
        F.swirl (wallChartInverse 0 x) t = 0 ∧ F.vorticity (wallChartInverse 0 x) t = 0 := by
  obtain ⟨ρ, hρ0, hρ, hz⟩ := hs t₀ ht₀
  refine ⟨ρ, hρ0, hρ, fun t ht htt x hx1 hx1' hx0 hxρ ↦ hz t ht htt _ ?_ ?_ ?_ ?_⟩
  · simp only [wallChartInverse]
    simp; linarith
  · simp only [wallChartInverse]
    simp; linarith
  · simpa [wallChartInverse] using hx0
  · have hn := EuclideanSpace.norm_sq_fin_two x
    have : ρ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hρ0.le hxρ 2
    simp only [wallChartInverse]
    simp
    nlinarith

/-- The supports of the descended fields: at the times up to `t₀` they vanish on the closed upper
half-plane outside one disc of radius `ρ < 1/16`. -/
theorem HasCylinderSupportsOn.descent {F : AxisymmetricFields} {times : Set ℝ}
    (hs : HasCylinderSupportsOn F times) {t₀ : ℝ} (ht₀ : t₀ ∈ times) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 16 ∧ ∀ t ∈ times, t ≤ t₀ → ∀ x : ℝ^2, 0 ≤ x 1 → ρ ≤ ‖x‖ →
      (descentFields F).vorticity x t = 0 ∧ descentMomentum F x t = 0 := by
  obtain ⟨ρ, hρ0, hρ, hz⟩ := hs.eq_zero_wallChartInverse ht₀
  refine ⟨ρ, hρ0, hρ, fun t ht htt x hx hxρ ↦ ?_⟩
  by_cases h8 : 1 / 8 ≤ ‖x‖
  · simp [descentFields, descentWeight, descentMomentum, descentCutoff_eq_zero h8]
  · push Not at h8
    have hn := EuclideanSpace.norm_sq_fin_two x
    have hn0 := norm_nonneg x
    have h64 : ‖x‖ ^ 2 < 1 / 64 := by nlinarith
    have hq := hz t ht htt x hx (by nlinarith [sq_nonneg (x 0)])
      (abs_le.2 ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 1)]⟩) hxρ
    simp [descentFields, descentMomentum, AxisymmetricFields.angularMomentum, hq.1, hq.2]

/-! ### The equations of the descent -/

/-- The wall chart with no shift undoes the inverse chart. -/
theorem wallChart_wallChartInverse_zero (x : ℝ^2) : wallChart 0 (wallChartInverse 0 x) = x := by
  ext i
  fin_cases i <;> simp [wallChart, wallChartInverse]

/-- The linear part of the inverse chart undoes the linear part of the chart. -/
theorem wallChartInverseLinear_wallChartLinear (v : ℝ^2) :
    wallChartInverseLinear (wallChartLinear v) = v := by
  ext i
  fin_cases i <;> simp [wallChartInverseLinear_apply, wallChartLinear_apply]

/-- `w⁻¹` maps the direction `e_x` to `e_z`. -/
theorem wallChartInverseLinear_single_zero :
    wallChartInverseLinear (single (0 : Fin 2) (1 : ℝ)) = single (1 : Fin 2) (1 : ℝ) := by
  rw [wallChartInverseLinear_apply]
  ext i
  fin_cases i <;> simp

/-- The meridian point of a point of the rescaled domain lies in the meridian. -/
theorem wallChartInverse_mem_meridian {x : ℝ^2} (hx : x ∈ rescaledDomain 1) :
    wallChartInverse 0 x ∈ meridian := by
  have h1 : x 1 < 1 := by simpa using hx.2.2
  have h0 : wallChartInverse 0 x 0 = 1 - x 1 := by simp [wallChartInverse]
  simp only [meridian, mem_ofPred_eq, h0]
  constructor <;> linarith [hx.2.1]

/-- At an admitted time the swirl of a classical solution is `C¹` in space. -/
theorem IsClassicalAxisymmetricSolutionOn.contDiff_swirl {F : AxisymmetricFields}
    {times : Set ℝ} (h : IsClassicalAxisymmetricSolutionOn F times) {t : ℝ} (ht : t ∈ times) :
    ContDiff ℝ 1 (fun p ↦ F.swirl p t) :=
  contDiffOn_univ.1 (h.regularity.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ _ ↦ ⟨mem_univ _, ht⟩)

/-- At an admitted time the angular vorticity of a classical solution is `C¹` in space. -/
theorem IsClassicalAxisymmetricSolutionOn.contDiff_vorticity {F : AxisymmetricFields}
    {times : Set ℝ} (h : IsClassicalAxisymmetricSolutionOn F times) {t : ℝ} (ht : t ∈ times) :
    ContDiff ℝ 1 (fun p ↦ F.vorticity p t) :=
  contDiffOn_univ.1 (h.regularity.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ _ ↦ ⟨mem_univ _, ht⟩)

/-- At an admitted time the angular momentum `r u^θ` of a classical solution is `C¹`. -/
theorem IsClassicalAxisymmetricSolutionOn.contDiff_angularMomentum {F : AxisymmetricFields}
    {times : Set ℝ} (h : IsClassicalAxisymmetricSolutionOn F times) {t : ℝ} (ht : t ∈ times) :
    ContDiff ℝ 1 (F.angularMomentum t) :=
  (proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul (h.contDiff_swirl ht)

/-- At an admitted time the descended momentum is differentiable in space. -/
theorem differentiable_descentMomentum {F : AxisymmetricFields} {times : Set ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F times) {t : ℝ} (ht : t ∈ times) :
    Differentiable ℝ (fun y ↦ descentMomentum F y t) := by
  have hA := (h.contDiff_angularMomentum ht).differentiable one_ne_zero
  have hQ : Differentiable ℝ (wallChartInverse 0) := fun y ↦
    (hasFDerivAt_wallChartInverse 0 y).differentiableAt
  exact ((descentCutoff.contDiff (n := 1)).differentiable one_ne_zero).mul (hA.comp hQ)

/-- At an admitted time the descended momentum is differentiable in time. -/
theorem differentiableAt_descentMomentum_time {F : AxisymmetricFields} {times : Set ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F times) {t : ℝ} (ht : t ∈ times) (x : ℝ^2) :
    DifferentiableAt ℝ (fun s ↦ descentMomentum F x s) t :=
  ((h.differentiableAt_time (wallChartInverse 0 x) t ht).1.const_mul _).const_mul _

/-- A function of time differentiable at `t ∈ [0, T)` and vanishing on `[0, T)` has derivative
zero at `t`. -/
theorem deriv_eq_zero_of_eqOn_Ico {g : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Ico 0 T)
    (hg : DifferentiableAt ℝ g t) (h0 : ∀ s ∈ Ico 0 T, g s = 0) : deriv g t = 0 := by
  have hT := Boussinesq.HalfPlane.lifeSpan_ofReal (ht.1.trans_lt ht.2)
  exact deriv_eq_zero_of_eqOn_lifeSpan (T := ENNReal.ofReal T) (hT ▸ ht) hg (hT ▸ h0)

/-- Beyond the disc of radius `1/16` the descended vorticity and momentum vanish at every
admitted time. -/
theorem HasCylinderSupportsOn.descent_eq_zero {F : AxisymmetricFields} {times : Set ℝ}
    (hs : HasCylinderSupportsOn F times) {s : ℝ} (hs' : s ∈ times) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hxr : 1 / 16 ≤ ‖x‖) :
    (descentFields F).vorticity x s = 0 ∧ descentMomentum F x s = 0 := by
  obtain ⟨ρ, -, hρ, hz⟩ := hs.descent hs'
  exact hz s hs' le_rfl x hx (by linarith)

/-- The cutoff of the descent is one near every point of the open disc of radius `1/16`. -/
theorem eventually_descentCutoff_eq_one {x : ℝ^2} (hx : ‖x‖ < 1 / 16) :
    ∀ᶠ y in 𝓝 x, descentCutoff y = 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact descentCutoff_eq_one (le_of_lt hy)

/-- Near a point of the rescaled domain the descended stream is the stream of the cylinder read
in the chart: the odd part is the stream itself on the closed meridian strip. -/
theorem descent_streamFunction_eventuallyEq {F : AxisymmetricFields} {times : Set ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F times) (ho : IsAxiallyOddOn F times) {t : ℝ}
    (ht : t ∈ times) {x : ℝ^2} (hx : x ∈ rescaledDomain 1) :
    (fun q ↦ (descentFields F).streamFunction q t) =ᶠ[𝓝 x]
      fun y ↦ F.stream (wallChartInverse 0 y) t := by
  have he := eqOn_oddStream (by norm_num : (0 : ℝ) < 2) (h.isStreamFunction ht)
    fun q hq ↦ ho t ht q hq.1.le hq.2.le
  have hc : Continuous fun y : ℝ^2 ↦ y 1 := (proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
  have hU : IsOpen ({y : ℝ^2 | 0 < y 1} ∩ {y | y 1 < 1}) :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hx1 : x 1 < 1 := by simpa using hx.2.2
  filter_upwards [hU.mem_nhds ⟨hx.2.1, hx1⟩] with y ⟨hy1, hy2⟩
  have hy1' : 0 < y 1 := hy1
  have hy2' : y 1 < 1 := hy2
  have hm : wallChartInverse 0 y ∈ closedMeridianStrip := by
    have h0 : wallChartInverse 0 y 0 = 1 - y 1 := by simp [wallChartInverse]
    simp only [closedMeridianStrip, mem_ofPred_eq, h0]
    constructor <;> linarith
  exact he hm

/-- The transport term of `g ∘ w⁻¹` by a velocity `V` at `w(p)` is the transport term of `g` by
`U` at `p` when `V(w(p))` is the image of `U(p)` under the chart. -/
theorem advectiveDerivative_wallChart_eq {f g : ℝ^2 → ℝ} {V U : ℝ^2 → ℝ^2} {p : ℝ^2}
    (hg : DifferentiableAt ℝ g p)
    (hf : f =ᶠ[𝓝 (wallChart 0 p)] fun y ↦ g (wallChartInverse 0 y))
    (hV : V (wallChart 0 p) = wallChartLinear (U p)) :
    advectiveDerivative V f (wallChart 0 p) = advectiveDerivative U g p := by
  have hg' : DifferentiableAt ℝ g (wallChartInverse 0 (wallChart 0 p)) := by
    rwa [wallChartInverse_wallChart]
  rw [PDE.advectiveDerivative, PDE.advectiveDerivative, hf.fderiv_eq,
    fderiv_comp_wallChartInverse_apply hg', wallChartInverse_wallChart, hV,
    wallChartInverseLinear_wallChartLinear]

/-- The descended momentum is transported by the velocity of the descended stream. -/
theorem descentMomentum_transport {F : AxisymmetricFields} {T : ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F (Ico 0 T)) (hs : HasCylinderSupportsOn F (Ico 0 T))
    (ho : IsAxiallyOddOn F (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ^2}
    (hx : x ∈ rescaledDomain 1) :
    deriv (fun s ↦ descentMomentum F x s) t +
      advectiveDerivative (rescaledVelocity 1 (fun q ↦ (descentFields F).streamFunction q t))
        (fun y ↦ descentMomentum F y t) x = 0 := by
  by_cases hn : ‖x‖ < 1 / 16
  -- near the wall point the cutoff is one and the momentum is `r u^θ` read in the chart
  · have hψ := descent_streamFunction_eventuallyEq h ho ht hx
    have hp := wallChartInverse_mem_meridian hx
    have hc := eventually_descentCutoff_eq_one hn
    obtain ⟨p, rfl⟩ : ∃ p, x = wallChart 0 p :=
      ⟨wallChartInverse 0 x, (wallChart_wallChartInverse_zero x).symm⟩
    rw [wallChartInverse_wallChart] at hp
    have hM : (fun y ↦ descentMomentum F y t) =ᶠ[𝓝 (wallChart 0 p)]
        fun y ↦ F.angularMomentum t (wallChartInverse 0 y) := by
      filter_upwards [hc] with y hy
      rw [descentMomentum, hy, one_mul]
    have hT : (fun s ↦ descentMomentum F (wallChart 0 p) s) = fun s ↦ F.angularMomentum s p :=
      funext fun s ↦ by rw [descentMomentum, hc.self_of_nhds, one_mul, wallChartInverse_wallChart]
    have hvel := rescaledVelocity_wallChart_eq
      (((h.regularity.2.2 t ht).differentiable (by norm_num)) p) hψ
    rw [hT, advectiveDerivative_wallChart_eq (U := F.meridionalVelocity t)
      (((h.contDiff_angularMomentum ht).differentiable one_ne_zero) p) hM hvel]
    exact h.swirl_equation p hp t ht
  -- beyond the support the momentum vanishes at all times near the point
  · have hn' : 1 / 16 ≤ ‖x‖ := not_lt.1 hn
    obtain ⟨ρ, -, hρ, hz⟩ := hs.descent ht
    have hd : deriv (fun s ↦ descentMomentum F x s) t = 0 :=
      deriv_eq_zero_of_eqOn_Ico ht (differentiableAt_descentMomentum_time h ht x)
        fun s hs' ↦ (hs.descent_eq_zero hs' hx.2.1.le hn').2
    have hxρ : ρ < ‖x‖ := by linarith
    have hm0 : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → descentMomentum F y t = 0 :=
      fun y hy hyρ ↦ (hz t ht le_rfl y hy hyρ.le).2
    rw [hd, PDE.advectiveDerivative, fderiv_eq_zero_of_eq_zero hm0 hx.2.1 hxρ]
    simp

/-- The temperature equation of the descent on the central cell. -/
theorem descent_temperature_equation {F : AxisymmetricFields} {T : ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F (Ico 0 T)) (hs : HasCylinderSupportsOn F (Ico 0 T))
    (ho : IsAxiallyOddOn F (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ^2}
    (hx : x ∈ rescaledDomain 1) :
    deriv (fun s ↦ (descentFields F).temperature x s) t +
        advectiveDerivative (rescaledVelocity 1 (fun q ↦ (descentFields F).streamFunction q t))
          (fun y ↦ (descentFields F).temperature y t) x = 0 := by
  have hm := descentMomentum_transport h hs ho ht hx
  have hdt := (differentiableAt_descentMomentum_time h ht x).hasDerivAt
  have hT : deriv (fun s ↦ (descentFields F).temperature x s) t =
      2 * descentMomentum F x t * deriv (fun s ↦ descentMomentum F x s) t := by
    rw [show (fun s ↦ (descentFields F).temperature x s) = fun s ↦ descentMomentum F x s ^ 2
      from rfl, (hdt.fun_pow 2).deriv]
    push_cast
    ring
  have hsq : (fun y ↦ (descentFields F).temperature y t) =
      fun y ↦ descentMomentum F y t * descentMomentum F y t := funext fun y ↦ sq _
  have hMd := (differentiable_descentMomentum h ht x).hasFDerivAt
  rw [PDE.advectiveDerivative] at hm
  rw [hT, PDE.advectiveDerivative, hsq, (hMd.fun_mul hMd).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  linear_combination (2 * descentMomentum F x t) * hm

/-- The vorticity equation of the descent on the central cell. -/
theorem descent_vorticity_equation {F : AxisymmetricFields} {T : ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F (Ico 0 T)) (hs : HasCylinderSupportsOn F (Ico 0 T))
    (ho : IsAxiallyOddOn F (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ^2}
    (hx : x ∈ rescaledDomain 1) :
    deriv (fun s ↦ (descentFields F).vorticity x s) t +
        advectiveDerivative (rescaledVelocity 1 (fun q ↦ (descentFields F).streamFunction q t))
          (fun y ↦ (descentFields F).vorticity y t) x =
      (∂[(0 : Fin 2)] (fun y ↦ (descentFields F).temperature y t)) x / radius 1 x ^ 4 := by
  by_cases hn : ‖x‖ < 1 / 16
  -- near the wall point the cutoff is one: the vorticity is `ω^θ / r` and the temperature is
  -- `(r u^θ)²` read in the chart, and the chart carries `∂_x` to `∂_z`
  · have hψ := descent_streamFunction_eventuallyEq h ho ht hx
    have hp := wallChartInverse_mem_meridian hx
    have hc := eventually_descentCutoff_eq_one hn
    obtain ⟨p, rfl⟩ : ∃ p, x = wallChart 0 p :=
      ⟨wallChartInverse 0 x, (wallChart_wallChartInverse_zero x).symm⟩
    rw [wallChartInverse_wallChart] at hp
    have hp1 : wallChart 0 p 1 = 1 - p 0 := by simp [wallChart]
    have hV : (fun y ↦ (descentFields F).vorticity y t) =ᶠ[𝓝 (wallChart 0 p)]
        fun y ↦ F.scaledVorticity t (wallChartInverse 0 y) := by
      filter_upwards [hc] with y hy
      have h0 : wallChartInverse 0 y 0 = 1 - y 1 := by simp [wallChartInverse]
      simp only [descentFields, descentWeight, AxisymmetricFields.scaledVorticity, hy, h0]
      ring
    have hθ : (fun y ↦ (descentFields F).temperature y t) =ᶠ[𝓝 (wallChart 0 p)]
        fun y ↦ (fun q ↦ F.angularMomentum t q ^ 2) (wallChartInverse 0 y) := by
      filter_upwards [hc] with y hy
      simp only [descentFields, descentMomentum, hy, one_mul]
    have hT : (fun s ↦ (descentFields F).vorticity (wallChart 0 p) s) =
        fun s ↦ F.scaledVorticity s p := funext fun s ↦ by
      simp only [descentFields, descentWeight, AxisymmetricFields.scaledVorticity,
        hc.self_of_nhds, wallChartInverse_wallChart, hp1, sub_sub_cancel]
      ring
    have hvel := rescaledVelocity_wallChart_eq
      (((h.regularity.2.2 t ht).differentiable (by norm_num)) p) hψ
    have hSd : DifferentiableAt ℝ (F.scaledVorticity t) p := by
      have h2 : DifferentiableAt ℝ (fun q : ℝ^2 ↦ q 0) p :=
        (proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
      have he : F.scaledVorticity t = fun q ↦ F.vorticity q t * (q 0)⁻¹ :=
        funext fun q ↦ div_eq_mul_inv _ _
      rw [he]
      exact (((h.contDiff_vorticity ht).differentiable one_ne_zero) p).fun_mul
        (h2.inv hp.1.ne')
    have hG : DifferentiableAt ℝ (fun q ↦ F.angularMomentum t q ^ 2)
        (wallChartInverse 0 (wallChart 0 p)) :=
      (((h.contDiff_angularMomentum ht).differentiable one_ne_zero) _).pow 2
    have hrhs : (∂[(0 : Fin 2)] (fun y ↦ (descentFields F).temperature y t)) (wallChart 0 p) =
        (∂[(1 : Fin 2)] (fun q ↦ F.angularMomentum t q ^ 2)) p := by
      rw [partialDeriv_congr_nhds 0 hθ]
      simp only [PDE.partialDeriv]
      rw [fderiv_comp_wallChartInverse_apply hG, wallChartInverse_wallChart,
        wallChartInverseLinear_single_zero]
    have hr : radius 1 (wallChart 0 p) = p 0 := by simp [radius, wallChart]
    rw [hT, advectiveDerivative_wallChart_eq (U := F.meridionalVelocity t) hSd hV hvel, hrhs, hr]
    exact h.vorticity_equation p hp t ht
  -- beyond the supports every term vanishes
  · have hn' : 1 / 16 ≤ ‖x‖ := not_lt.1 hn
    obtain ⟨ρ, -, hρ, hz⟩ := hs.descent ht
    have hd : deriv (fun s ↦ (descentFields F).vorticity x s) t = 0 :=
      deriv_eq_zero_of_eqOn_Ico ht
        ((h.differentiableAt_time (wallChartInverse 0 x) t ht).2.const_mul (descentWeight x))
        fun s hs' ↦ (hs.descent_eq_zero hs' hx.2.1.le hn').1
    have hxρ : ρ < ‖x‖ := by linarith
    have hω0 : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → (descentFields F).vorticity y t = 0 :=
      fun y hy hyρ ↦ (hz t ht le_rfl y hy hyρ.le).1
    have hθ0 : ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ → (descentFields F).temperature y t = 0 :=
      fun y hy hyρ ↦ by simp [descentFields, (hz t ht le_rfl y hy hyρ.le).2]
    have hf := fderiv_eq_zero_of_eq_zero hω0 hx.2.1 hxρ
    have hpd := partialDeriv_eq_zero_of_eq_zero hθ0 0 hx.2.1 hxρ
    rw [hd, PDE.advectiveDerivative, hf, hpd]
    simp

/-- The inverse chart is smooth. -/
theorem contDiff_wallChartInverse_zero : ContDiff ℝ (⊤ : ℕ∞) (wallChartInverse 0) := by
  rw [← physicalPoint_one]
  exact contDiff_physicalPoint 1

/-- The descended fields have the classical regularity of the wall system. -/
theorem hasClassicalVorticityStreamRegularityOn_descentFields {F : AxisymmetricFields}
    {times : Set ℝ} (h : IsClassicalAxisymmetricSolutionOn F times) :
    HasClassicalVorticityStreamRegularityOn (descentFields F) times := by
  have hQ : ContDiff ℝ 1 (fun xt : ℝ^2 × ℝ ↦ (wallChartInverse 0 xt.1, xt.2)) :=
    ((contDiff_wallChartInverse_zero.of_le (by norm_num)).comp contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo (fun xt : ℝ^2 × ℝ ↦ (wallChartInverse 0 xt.1, xt.2)) (univ ×ˢ times)
      (univ ×ˢ times) := fun xt hxt ↦ ⟨mem_univ _, hxt.2⟩
  have hsw := h.regularity.1.comp hQ.contDiffOn hmaps
  have hvo := h.regularity.2.1.comp hQ.contDiffOn hmaps
  have hχ : ContDiff ℝ 1 (fun xt : ℝ^2 × ℝ ↦ descentCutoff xt.1) :=
    descentCutoff.contDiff.comp contDiff_fst
  have hw : ContDiff ℝ 1 (fun xt : ℝ^2 × ℝ ↦ descentWeight xt.1) :=
    (contDiff_descentWeight.of_le (by norm_num)).comp contDiff_fst
  have hr : ContDiff ℝ 1 (fun xt : ℝ^2 × ℝ ↦ wallChartInverse 0 xt.1 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.comp
      ((contDiff_wallChartInverse_zero.of_le (by norm_num)).comp contDiff_fst)
  refine ⟨hw.contDiffOn.mul hvo, ?_, fun {x t} ht ↦ ?_, fun {x t} ht ↦ ?_, fun {t} ht ↦ ?_⟩
  · exact (hχ.contDiffOn.mul (hr.contDiffOn.mul hsw)).pow 2
  · exact (h.differentiableAt_time _ t ht).2.const_mul _
  · exact (((h.differentiableAt_time _ t ht).1.const_mul _).const_mul _).pow 2
  · exact ((contDiff_oddStream (h.regularity.2.2 t ht)).of_le (by norm_num)).comp
      (contDiff_wallChartInverse_zero.of_le (by norm_num))

/-- The descended stream is the stream function of the cell for the descended vorticity. -/
theorem isRescaledStream_descentFields {F : AxisymmetricFields} {times : Set ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F times) (hs : HasCylinderSupportsOn F times)
    (ho : IsAxiallyOddOn F times) {t : ℝ} (ht : t ∈ times) :
    IsRescaledStream 1 (fun x ↦ (descentFields F).vorticity x t)
      (fun x ↦ (descentFields F).streamFunction x t) := by
  have hodd : ∀ ⦃x : ℝ^2⦄, x ∈ meridianDomain →
      F.vorticity (axialReflection x) t = -F.vorticity x t := fun x hx ↦
    ho t ht x hx.1.le hx.2.le
  obtain ⟨ρ, -, hρ, hz⟩ := hs.eq_zero_wallChartInverse ht
  have hst := isStreamFunction_oddStream (by norm_num) (h.isStreamFunction ht) hodd
  have h3 := isRescaledStream_of_isStreamFunction (ω := fun x ↦ (descentFields F).vorticity x t)
    one_pos hst ((contDiff_oddStream (h.regularity.2.2 t ht)).of_le (by norm_num))
    (oddStream_axialReflection _) (fun x hx ↦ ?_)
  · convert h3 using 1
    funext x
    simp [descentFields, physicalPoint_one]
  · rw [physicalPoint_one]
    have hx1 : 1 - x 1 ≠ 0 := by
      have := hx.2.2
      norm_num at this
      linarith
    by_cases h16 : ‖x‖ ≤ 1 / 16
    · simp only [descentFields, descentWeight, descentCutoff_eq_one h16, radius]
      field_simp
    · push Not at h16
      have hv := (hz t ht le_rfl x hx.2.1.le (by have := hx.2.2; norm_num at this; linarith)
        (by have := hx.1; norm_num at this; exact this.le) (by linarith)).2
      simp [descentFields, hv]

/-- **The descent solves the wall system.** -/
theorem isWallSolutionOn_descentFields {F : AxisymmetricFields} {T : ℝ} (hT : 0 < T)
    (h : IsClassicalAxisymmetricSolutionOn F (Ico 0 T)) (hs : HasCylinderSupportsOn F (Ico 0 T))
    (ho : IsAxiallyOddOn F (Ico 0 T)) :
    IsWallSolutionOn (descentFields F) (lifeSpan (ENNReal.ofReal T)) := by
  rw [Boussinesq.HalfPlane.lifeSpan_ofReal hT]
  exact ⟨hasClassicalVorticityStreamRegularityOn_descentFields h,
    fun t ht x hx ↦ descent_temperature_equation h hs ho ht hx,
    fun t ht x hx ↦ descent_vorticity_equation h hs ho ht hx,
    fun t ht ↦ isRescaledStream_descentFields h hs ho ht⟩

/-- The descended fields have supports below `1/16`. -/
theorem hasWallSupportsOn_descentFields {F : AxisymmetricFields} {T : ℝ} (hT : 0 < T)
    (hs : HasCylinderSupportsOn F (Ico 0 T)) :
    HasWallSupportsOn (descentFields F) (ENNReal.ofReal T) := by
  rw [HasWallSupportsOn, Boussinesq.HalfPlane.lifeSpan_ofReal hT]
  intro t₀ ht₀
  obtain ⟨ρ, -, hρ, hz⟩ := hs.descent ht₀
  refine ⟨ρ, hρ, fun t ht x hx hxρ ↦ ?_⟩
  have h := hz t ⟨ht.1, ht.2.trans_lt ht₀.2⟩ ht.2 x hx hxρ
  exact ⟨by simp [descentFields, h.2], h.1⟩

/-! ### Uniqueness in the cylinder -/

/-- The rescaled domain lies in the closed cell. -/
theorem rescaledDomain_subset_closedRescaledCell (c : ℝ) :
    rescaledDomain c ⊆ closedRescaledCell c := fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

/-- The descended momentum is jointly `C¹`. -/
theorem contDiffOn_descentMomentum {F : AxisymmetricFields} {times : Set ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F times) :
    ContDiffOn ℝ 1 (fun xt : ℝ^2 × ℝ ↦ descentMomentum F xt.1 xt.2) (univ ×ˢ times) := by
  have hQ : ContDiff ℝ 1 (fun xt : ℝ^2 × ℝ ↦ (wallChartInverse 0 xt.1, xt.2)) :=
    ((contDiff_wallChartInverse_zero.of_le (by norm_num)).comp contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo (fun xt : ℝ^2 × ℝ ↦ (wallChartInverse 0 xt.1, xt.2)) (univ ×ˢ times)
      (univ ×ˢ times) := fun xt hxt ↦ ⟨mem_univ _, hxt.2⟩
  have hsw := h.regularity.1.comp hQ.contDiffOn hmaps
  have hχ : ContDiff ℝ 1 (fun xt : ℝ^2 × ℝ ↦ descentCutoff xt.1) :=
    descentCutoff.contDiff.comp contDiff_fst
  have hr : ContDiff ℝ 1 (fun xt : ℝ^2 × ℝ ↦ wallChartInverse 0 xt.1 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.comp
      ((contDiff_wallChartInverse_zero.of_le (by norm_num)).comp contDiff_fst)
  exact hχ.contDiffOn.mul (hr.contDiffOn.mul hsw)

/-- **The descended momentum of `F'` is transported by the wall law of the descended vorticity of
`F`**, at a time at which the two descended vorticities agree on the closed upper half-plane: the
descended streams then agree on the closed cell, so their velocities agree on the open cell, and
the velocity of the cell acts as the wall law on functions supported in the disc of radius
`1/16`; beyond the cell every term vanishes. -/
theorem descentMomentum_transport_wallLaw {F F' : AxisymmetricFields} {T T' : ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F (Ico 0 T)) (hs : HasCylinderSupportsOn F (Ico 0 T))
    (ho : IsAxiallyOddOn F (Ico 0 T)) (h' : IsClassicalAxisymmetricSolutionOn F' (Ico 0 T'))
    (hs' : HasCylinderSupportsOn F' (Ico 0 T')) (ho' : IsAxiallyOddOn F' (Ico 0 T'))
    {s : ℝ} (hsT : s ∈ Ico 0 T) (hsT' : s ∈ Ico 0 T')
    (hω : ∀ y : ℝ^2, 0 ≤ y 1 →
      (descentFields F).vorticity y s = (descentFields F').vorticity y s)
    {x : ℝ^2} (hx : 0 < x 1) :
    deriv (fun s' ↦ descentMomentum F' x s') s +
      advectiveDerivative (wallLaw fun y ↦ (descentFields F).vorticity y s)
        (fun y ↦ descentMomentum F' y s) x = 0 := by
  obtain ⟨ρ, -, hρ, hz⟩ := hs.descent hsT
  obtain ⟨ρ', -, hρ', hz'⟩ := hs'.descent hsT'
  have hR : max ρ ρ' < 1 / 16 := max_lt hρ hρ'
  have hω1 := (hasClassicalVorticityStreamRegularityOn_descentFields h).vorticity_spatial_contDiff
    hsT
  have hstr := isRescaledStream_descentFields h hs ho hsT
  have hodd := hstr.isTangentiallyOdd hω1.continuous (ρ := ρ) (by linarith)
    (fun y hy hyρ ↦ (hz s hsT le_rfl y hy hyρ).1)
  have hωR : ∀ y : ℝ^2, 0 ≤ y 1 → max ρ ρ' < ‖y‖ → (descentFields F).vorticity y s = 0 :=
    fun y hy hyR ↦ (hz s hsT le_rfl y hy ((le_max_left _ _).trans hyR.le)).1
  have hgR : ∀ y : ℝ^2, 0 ≤ y 1 → max ρ ρ' < ‖y‖ → descentMomentum F' y s = 0 :=
    fun y hy hyR ↦ (hz' s hsT' le_rfl y hy ((le_max_right _ _).trans hyR.le)).2
  rw [← advectiveDerivative_rescaledVelocity_eq_wallLaw hω1.continuous.continuousOn hodd hR hωR
    hstr hgR hx]
  by_cases hD : x ∈ rescaledDomain 1
  · have hstr' := (isRescaledStream_descentFields h' hs' ho' hsT').congr_vorticity
      (fun y hy ↦ hω y hy.2.1.le)
    have heq := hstr'.eqOn one_pos hstr
    have hev : (fun q ↦ (descentFields F').streamFunction q s) =ᶠ[𝓝 x]
        fun q ↦ (descentFields F).streamFunction q s := by
      filter_upwards [isOpen_rescaledDomain_one.mem_nhds hD] with y hy
      exact heq (rescaledDomain_subset_closedRescaledCell 1 hy)
    have hv : rescaledVelocity 1 (fun q ↦ (descentFields F').streamFunction q s) x =
        rescaledVelocity 1 (fun q ↦ (descentFields F).streamFunction q s) x := by
      simp only [rescaledVelocity, partialDeriv_congr_nhds 0 hev, partialDeriv_congr_nhds 1 hev,
        hev.eq_of_nhds]
    have he := descentMomentum_transport h' hs' ho' hsT' hD
    rw [PDE.advectiveDerivative, hv] at he
    rw [PDE.advectiveDerivative]
    exact he
  · have h1 := one_le_norm_of_notMem_rescaledDomain hx hD
    have hT' : 0 < T' := hsT'.1.trans_lt hsT'.2
    have hlife := Boussinesq.HalfPlane.lifeSpan_ofReal hT'
    have hd : deriv (fun s' ↦ descentMomentum F' x s') s = 0 := by
      refine deriv_eq_zero_of_eqOn_lifeSpan (T := ENNReal.ofReal T') (by rw [hlife]; exact hsT')
        (differentiableAt_descentMomentum_time h' hsT' x) fun s' hs'' ↦ ?_
      rw [hlife] at hs''
      obtain ⟨ρ'', -, hρ'', hz''⟩ := hs'.descent hs''
      exact (hz'' s' hs'' le_rfl x hx.le (by linarith)).2
    rw [hd, PDE.advectiveDerivative, fderiv_eq_zero_of_eq_zero hgR hx (by linarith)]
    simp

/-- **Uniqueness in the cylinder.** A classical solution on `[0, T)` with the supports and the
oddness of the class, from the data `(u₀, ω₀)`, is the only such solution from these data
(`IsUniqueCylinderSolution`). Proof: the descents of two such solutions solve the wall system
with supports below `1/16` from the same data, so their vorticities agree
(`IsWallSolutionOn.eq_of_hasWallSupportsOn`); the descended momenta are transported by the same
velocity from the same data, so they agree (`HalfPlaneSystem.IsSolutionOn.eq_of_transport`); near
the wall the descended fields are the cylinder fields, away from it the swirls and the angular
vorticities of both solutions vanish, the
period carries the equalities to the whole strip, and the stream functions agree by the
uniqueness of the stream function of the cylinder. -/
theorem IsClassicalAxisymmetricSolutionOn.isUniqueCylinderSolution {F : AxisymmetricFields}
    {T : ℝ} {u₀ ω₀ : ℝ^2 → ℝ} (h : IsClassicalAxisymmetricSolutionOn F (Ico 0 T))
    (hs : HasCylinderSupportsOn F (Ico 0 T)) (ho : IsAxiallyOddOn F (Ico 0 T))
    (hd : ∀ p : ℝ^2, 0 ≤ p 0 → p 0 ≤ 1 → F.swirl p 0 = u₀ p ∧ F.vorticity p 0 = ω₀ p) :
    IsUniqueCylinderSolution F T u₀ ω₀ := by
  intro T' F' h' hs' ho' hd' t ht htT
  have hT : 0 < T := ht.1.trans_lt htT
  have hT' : 0 < T' := ht.1.trans_lt ht.2
  have htI : t ∈ Ico 0 (min T T') := ⟨ht.1, lt_min htT ht.2⟩
  have hlife : lifeSpan (min (ENNReal.ofReal T) (ENNReal.ofReal T')) = Ico 0 (min T T') := by
    rw [← ENNReal.ofReal_mono.map_min, Boussinesq.HalfPlane.lifeSpan_ofReal (lt_min hT hT')]
  have hIT : ∀ {s : ℝ}, s ∈ Ico 0 (min T T') → s ∈ Ico 0 T := fun hs ↦
    ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hIT' : ∀ {s : ℝ}, s ∈ Ico 0 (min T T') → s ∈ Ico 0 T' := fun hs ↦
    ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  -- The data of the descents agree.
  have hdata : ∀ y : ℝ^2, 0 ≤ y 1 →
      (descentFields F').vorticity y 0 = (descentFields F).vorticity y 0 ∧
        descentMomentum F' y 0 = descentMomentum F y 0 := by
    intro y hy
    by_cases h8 : 1 / 8 ≤ ‖y‖
    · simp [descentFields, descentWeight, descentMomentum, descentCutoff_eq_zero h8]
    · push Not at h8
      have hn := EuclideanSpace.norm_sq_fin_two y
      have hn0 := norm_nonneg y
      have hy1 : y 1 ≤ 1 := by nlinarith [sq_nonneg (y 0)]
      have hq0 : 0 ≤ wallChartInverse 0 y 0 := by simp [wallChartInverse]; linarith
      have hq1 : wallChartInverse 0 y 0 ≤ 1 := by simp [wallChartInverse]; linarith
      obtain ⟨h1, h2⟩ := hd _ hq0 hq1
      obtain ⟨h1', h2'⟩ := hd' _ hq0 hq1
      simp [descentFields, descentMomentum, AxisymmetricFields.angularMomentum, h1, h2, h1', h2']
  -- The descents solve the wall system with supports below `1/16` from the same data.
  have hW := isWallSolutionOn_descentFields hT h hs ho
  have hW' := isWallSolutionOn_descentFields hT' h' hs' ho'
  have hS := hasWallSupportsOn_descentFields hT hs
  have hS' := hasWallSupportsOn_descentFields hT' hs'
  have hωI : ∀ s ∈ Ico 0 (min T T'), ∀ y : ℝ^2, 0 ≤ y 1 →
      (descentFields F).vorticity y s = (descentFields F').vorticity y s := by
    intro s hs₁ y hy
    refine (hW.eq_of_hasWallSupportsOn (ω₀ := fun y ↦ (descentFields F).vorticity y 0)
      (θ₀ := fun y ↦ (descentFields F).temperature y 0) (fun _ _ ↦ ⟨rfl, rfl⟩) hS hW'
      (fun y hy ↦ ⟨(hdata y hy).1, by simp [descentFields, (hdata y hy).2]⟩) hS' s
      (by rw [hlife]; exact hs₁) y hy).1
  -- The descended momenta are transported by the same velocity from the same data.
  have hsol := (hW.isSolutionOn_of_supports hS).mono
    (Boussinesq.HalfPlane.lifeSpan_mono (min_le_left (ENNReal.ofReal T) (ENNReal.ofReal T')))
  rw [hlife] at hsol
  have hm : ∀ y : ℝ^2, 0 ≤ y 1 → descentMomentum F y t = descentMomentum F' y t := by
    intro y hy
    refine hsol.eq_of_transport isVelocityLaw_wall ht.1 (fun s hs₁ ↦ ⟨hs₁.1, hs₁.2.trans_lt htI.2⟩)
      ((contDiffOn_descentMomentum h).mono (prod_mono subset_rfl fun s hs₁ ↦ hIT hs₁))
      (fun {x s} hs₁ ↦ differentiableAt_descentMomentum_time h (hIT hs₁) x)
      (fun {x s} hx hs₁ ↦ descentMomentum_transport_wallLaw h hs ho h hs ho (hIT hs₁) (hIT hs₁)
        (fun _ _ ↦ rfl) hx)
      ((contDiffOn_descentMomentum h').mono (prod_mono subset_rfl fun s hs₁ ↦ hIT' hs₁))
      (fun {x s} hs₁ ↦ differentiableAt_descentMomentum_time h' (hIT' hs₁) x)
      (fun {x s} hx hs₁ ↦ descentMomentum_transport_wallLaw h hs ho h' hs' ho' (hIT hs₁)
        (hIT' hs₁) (hωI s hs₁) hx)
      (fun y hy ↦ (hdata y hy).2.symm) hy
  -- On one period cell: near the wall the descended fields are the cylinder fields, away from
  -- the wall the swirls and the angular vorticities of both solutions vanish.
  have hcell : ∀ q : ℝ^2, 0 ≤ q 0 → q 0 ≤ 1 → |q 1| ≤ 1 →
      F'.swirl q t = F.swirl q t ∧ F'.vorticity q t = F.vorticity q t := by
    intro q hq0 hq1 hqz
    obtain ⟨ρ, hρ0, hρ, hz⟩ := hs t (hIT htI)
    obtain ⟨ρ', hρ0', hρ', hz'⟩ := hs' t (hIT' htI)
    by_cases hfar : (1 / 16 : ℝ) ^ 2 ≤ (q 0 - 1) ^ 2 + q 1 ^ 2
    · have e := hz t (hIT htI) le_rfl q hq0 hq1 hqz (by nlinarith)
      have e' := hz' t (hIT' htI) le_rfl q hq0 hq1 hqz (by nlinarith)
      rw [e.1, e.2, e'.1, e'.2]
      exact ⟨rfl, rfl⟩
    · push Not at hfar
      set x := wallChart 0 q with hxq
      have hQ : wallChartInverse 0 x = q := wallChartInverse_wallChart 0 q
      have hx0 : x 0 = q 1 := by simp [hxq, wallChart]
      have hx1 : x 1 = 1 - q 0 := by simp [hxq, wallChart]
      have hn : ‖x‖ ^ 2 < (1 / 16) ^ 2 := by
        rw [EuclideanSpace.norm_sq_fin_two, hx0, hx1]; nlinarith
      have hn' : ‖x‖ ≤ 1 / 16 :=
        (pow_lt_pow_iff_left₀ (norm_nonneg x) (by norm_num) two_ne_zero).1 hn |>.le
      have hq0' : 0 < q 0 := by nlinarith [sq_nonneg (q 1)]
      have hxy : 0 ≤ x 1 := by rw [hx1]; linarith
      have hv := hωI t htI x hxy
      have hmx := hm x hxy
      simp only [descentFields, descentWeight, descentMomentum, descentCutoff_eq_one hn', hQ,
        AxisymmetricFields.angularMomentum, hx1, one_mul] at hv hmx
      have hne : (1 : ℝ) / (1 - (1 - q 0)) ≠ 0 := by
        rw [sub_sub_cancel]; exact one_div_ne_zero hq0'.ne'
      exact ⟨(mul_left_cancel₀ hq0'.ne' hmx).symm, (mul_left_cancel₀ hne hv).symm⟩
  -- The period carries the equalities to the strip.
  have hstrip : ∀ q : ℝ^2, 0 ≤ q 0 → q 0 ≤ 1 →
      F'.swirl q t = F.swirl q t ∧ F'.vorticity q t = F.vorticity q t := by
    intro q hq0 hq1
    obtain ⟨n, hn⟩ := exists_periodShift_eq (q 1)
    set q' : ℝ^2 := q - single 1 ((n : ℝ) * 2) with hq'
    have hqq : q = q' + single 1 ((n : ℝ) * 2) := by rw [hq', sub_add_cancel]
    have hq'0 : q' 0 = q 0 := by simp [hq']
    have hq'1 : q' 1 = q 1 - periodShift (q 1) := by simp [hq', hn]
    have hmem := sub_periodShift_mem (q 1)
    have hc := hcell q' (by rw [hq'0]; exact hq0) (by rw [hq'0]; exact hq1)
      (abs_le.2 ⟨by rw [hq'1]; exact hmem.1, by rw [hq'1]; exact hmem.2.le⟩)
    have e1 := eq_of_isStreamFunction_periodic (ψ := fun x ↦ F'.swirl x t)
      (fun x ↦ (h'.periodic x t (hIT' htI)).1) n q'
    have e2 := eq_of_isStreamFunction_periodic (ψ := fun x ↦ F.swirl x t)
      (fun x ↦ (h.periodic x t (hIT htI)).1) n q'
    have e3 := eq_of_isStreamFunction_periodic (ψ := fun x ↦ F'.vorticity x t)
      (fun x ↦ (h'.periodic x t (hIT' htI)).2.1) n q'
    have e4 := eq_of_isStreamFunction_periodic (ψ := fun x ↦ F.vorticity x t)
      (fun x ↦ (h.periodic x t (hIT htI)).2.1) n q'
    rw [hqq, e1, e2, e3, e4]
    exact hc
  -- The stream functions agree by the uniqueness of the stream function of the cylinder.
  intro p hp0 hp1
  refine ⟨(hstrip p hp0 hp1).1, (hstrip p hp0 hp1).2, ?_⟩
  exact IsStreamFunction.eqOn (by norm_num)
    ((h'.isStreamFunction (hIT' htI)).congr_vorticity fun q hq ↦ (hstrip q hq.1.le hq.2.le).2)
    (h.isStreamFunction (hIT htI)) ⟨hp0, hp1⟩

end Euler.BoundaryBlowup
