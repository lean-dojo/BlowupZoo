/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Blowup.Lift
public import EulerBlowup.Boundary.LocalTheory.PhysicalStream
public import EulerBlowup.Boundary.Normalization.Swirl
import PDE.FDeriv.Calculus
import EulerBlowup.Boundary.LocalTheory.WellPosednessUniqueness

/-!
# Lifting a wall solution to the inviscid, unforced 3D axisymmetric Euler equations with swirl

## Motivation

The analysis produces a solution of the system near the wall, in the wall coordinates. Is it the
restriction of a classical solution in the whole periodic cylinder with a solid wall,
from smooth data, as the statement of the blowup theorem requires? (step 6 of the Euler outline,
question `bb-steps`)

## The idea

A solution `P` of the physical system near the wall (`IsWallSolutionOn`) in the wall coordinates
`x = z`, `y = 1 - r` gives a classical solution of the axisymmetric Euler equations in the
cylinder (`IsClassicalAxisymmetricSolutionOn`), through the cell lifts of `Lift.lean`:

* the angular vorticity `ω^θ(r, z) = r cellLift ω(r, z)`, which is `r ω(z, 1 - r)` on the cell
  `|z| ≤ 1`;
* the swirl `u^θ = cellLift a / r` with the angular momentum `a` carried by the particle field,
  `θ = a²` (`exists_carriedSwirl`), so `r u^θ = a(z, 1 - r)` on the cell;
* the angular stream function of the cylinder of `exists_physicalStream_of_hasWallSlicesOn`,
  whose source is the angular vorticity on the meridian `0 < r < 1`.

Near a point `p` of the meridian the lifts are `ζ η f ∘ w` for the wall chart
`w(q) = (q 1 - d, 1 - q 0)` (`wallChart`) and the cutoffs `ζ`, `η` of the cell profile. Where the
wall point `w(p)` is in the disk of radius `1/8` the cutoffs are one, the chart carries the
meridional velocity `(u^r, u^z)` to the velocity `(u^z, -u^r)` of the wall system
(`rescaledVelocity_wallChart_eq`), and the equations of the cylinder are those of the wall
system. Elsewhere the fields vanish near `w(p)` at the time considered, and both sides of the
equations vanish.

## Main results

* `liftFields P a φ` (definition, **construction**): the fields of the cylinder, from the fields
  `P` near the wall, the angular momentum `a` and the stream functions `φ(t)`.
* `liftFields_swirl_equation`, `liftFields_vorticity_equation`, `liftFields_stream_equation`:
  the three equations of the axisymmetric system at the points of the meridian.
* `isClassicalAxisymmetricSolutionOn_liftFields`: the lifted fields solve the axisymmetric Euler
  equations on the life span of the solution near the wall, for **all** solutions near the wall
  with slices of order `k ≥ 2`, a particle field, a carried angular momentum `a` with `θ = a²`
  and physical stream functions of the slices.
* `exists_axisymmetricFields`: for all solutions near the wall with slices of order `k ≥ 9` and
  smooth data `(ω_p, a_p²)` with the symmetries and vanishing outside the disk of radius `1/16`,
  there are axisymmetric fields solving the Euler equations and smooth data representatives
  with the symmetry and the period of `FiniteTimeBlowup`, vanishing at distance at least `1/8`
  from the wall point, and on the closed cell `|x| ≤ 1`, `0 ≤ y ≤ 1`:
  `ω^θ(1 - y, x) = (1 - y) ω(x, y)`,
  `θ(x, y) = ((1 - y) u^θ(1 - y, x))²`, the stream of the cylinder is the stream near the wall,
  `(1 - y) u^θ₀(1 - y, x) = a_p(x, y)` and `ω^θ₀(1 - y, x) = (1 - y) ω_p(x, y)`; the fields
  are in the class of the uniqueness in the cylinder (`HasCylinderSupportsOn`,
  `IsAxiallyOddOn`).
* `liftFields_hasCylinderSupportsOn`, `liftFields_isAxiallyOddOn`: the lifted swirl and angular
  vorticity vanish on
  every compact interval of times outside one half-disc of radius below `1/16` about the wall
  point, and their angular vorticity is odd in `z` on the closed strip.
* `wallChart d`, `wallChartInverse d` (definitions), `rescaledVelocity_wallChart_eq`: the chart
  between the meridian and the wall coordinates, and the velocity in the chart.
* `IsClassicalAxisymmetricSolutionOn.mono`: a classical solution on a set of times is one on a
  subset.

## Relations

The lifts and the data representatives `wallSwirlData`, `wallVorticityData` are in `Lift.lean`.
The angular momentum is `exists_carriedSwirl` (`Normalization/Swirl.lean`) and the stream
function of the cylinder is `exists_physicalStream_of_hasWallSlicesOn`
(`LocalTheory/PhysicalStream.lean`). The classes `IsWallSolutionOn`, `HasWallSlicesOn` and
`IsWallParticleField` are in `Interfaces/WellPosedness.lean`, and
`IsClassicalAxisymmetricSolutionOn` in `Interfaces/Statements.lean`.

`Physical.lean` uses `exists_axisymmetricFields` and
`IsClassicalAxisymmetricSolutionOn.mono` to turn the global solution near the wall into the
blowup of the cylinder, and `liftFields_hasCylinderSupportsOn` and `liftFields_isAxiallyOddOn`
put the lift in the class of `IsUniqueCylinderSolution` (`Descent.lean`).

## What stays open

Nothing in this module. The solution near the wall, its slices and its particle field are
hypotheses here; they come from the local theory and the closing argument.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_congr_nhds)

namespace Euler.BoundaryBlowup

open Set Filter Euler.Cylinder PDE.Common EuclideanSpace Boussinesq Boussinesq.BoundaryBlowup
open Boussinesq.HalfPlane (lifeSpan)
open PDE (laplacian advectiveDerivative)
open SobolevSpace.GraphSpace.HigherOrderReflection
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

/-! ### The wall chart -/

/-- The wall point `(z - d, 1 - r)` of the meridian point `q = (r, z)`, for the shift `d` of a
period. -/
def wallChart (d : ℝ) (q : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![q 1 - d, 1 - q 0]

/-- The meridian point `(1 - y, x + d)` of the wall point `x = (x, y)`. -/
def wallChartInverse (d : ℝ) (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![1 - x 1, x 0 + d]

/-- The linear part `(v_r, v_z) ↦ (v_z, -v_r)` of the wall chart. -/
def wallChartLinear : ℝ^2 →L[ℝ] ℝ^2 :=
  (proj (1 : Fin 2)).smulRight (single (0 : Fin 2) (1 : ℝ)) -
    (proj (0 : Fin 2)).smulRight (single (1 : Fin 2) (1 : ℝ))

/-- The linear part `(v_x, v_y) ↦ (-v_y, v_x)` of the inverse chart. -/
def wallChartInverseLinear : ℝ^2 →L[ℝ] ℝ^2 :=
  (proj (0 : Fin 2)).smulRight (single (1 : Fin 2) (1 : ℝ)) -
    (proj (1 : Fin 2)).smulRight (single (0 : Fin 2) (1 : ℝ))

/-- The linear part of the wall chart in coordinates: it sends `(v_r, v_z)` to `(v_z, -v_r)`. -/
theorem wallChartLinear_apply (v : ℝ^2) : wallChartLinear v = WithLp.toLp 2 ![v 1, -v 0] := by
  ext i
  fin_cases i <;> simp [wallChartLinear]

/-- The linear part of the inverse chart in coordinates: it sends `(v_x, v_y)` to `(-v_y, v_x)`. -/
theorem wallChartInverseLinear_apply (v : ℝ^2) :
    wallChartInverseLinear v = WithLp.toLp 2 ![-v 1, v 0] := by
  ext i
  fin_cases i <;> simp [wallChartInverseLinear]

/-- The wall chart is affine: its derivative at every point is its linear part `wallChartLinear`. -/
theorem hasFDerivAt_wallChart (d : ℝ) (q : ℝ^2) : HasFDerivAt (wallChart d) wallChartLinear q := by
  have h : wallChart d = fun q ↦ wallChartLinear q + WithLp.toLp 2 ![-d, 1] := by
    funext q
    ext i
    fin_cases i <;> simp [wallChart, wallChartLinear_apply] <;> ring
  rw [h]
  exact wallChartLinear.hasFDerivAt.add_const _

/-- The inverse chart is affine: its derivative at every point is its linear part
`wallChartInverseLinear`. -/
theorem hasFDerivAt_wallChartInverse (d : ℝ) (x : ℝ^2) :
    HasFDerivAt (wallChartInverse d) wallChartInverseLinear x := by
  have h : wallChartInverse d = fun x ↦ wallChartInverseLinear x + WithLp.toLp 2 ![1, d] := by
    funext x
    ext i
    fin_cases i
    · simp [wallChartInverse, wallChartInverseLinear_apply]
      ring
    · simp [wallChartInverse, wallChartInverseLinear_apply]
  rw [h]
  exact wallChartInverseLinear.hasFDerivAt.add_const _

/-- The inverse chart undoes the wall chart: it sends the wall point of a meridian point `q` back to
`q`. -/
theorem wallChartInverse_wallChart (d : ℝ) (q : ℝ^2) : wallChartInverse d (wallChart d q) = q := by
  ext i
  fin_cases i <;> simp [wallChart, wallChartInverse]

/-- The wall chart is continuous. -/
theorem continuous_wallChart (d : ℝ) : Continuous (wallChart d) :=
  continuous_iff_continuousAt.2 fun q ↦ (hasFDerivAt_wallChart d q).continuousAt

/-- The derivative of `f ∘ w` in a direction is the derivative of `f` in the image direction. -/
theorem fderiv_comp_wallChart_apply {f : ℝ^2 → ℝ} {d : ℝ} {q : ℝ^2}
    (hf : DifferentiableAt ℝ f (wallChart d q)) (v : ℝ^2) :
    fderiv ℝ (fun q' ↦ f (wallChart d q')) q v =
      fderiv ℝ f (wallChart d q) (wallChartLinear v) := by
  have h := (hf.hasFDerivAt.comp q (hasFDerivAt_wallChart d q)).fderiv
  rw [show (fun q' ↦ f (wallChart d q')) = f ∘ wallChart d from rfl, h]
  rfl

/-- The derivative of `f ∘ w⁻¹` in a direction. -/
theorem fderiv_comp_wallChartInverse_apply {f : ℝ^2 → ℝ} {d : ℝ} {x : ℝ^2}
    (hf : DifferentiableAt ℝ f (wallChartInverse d x)) (v : ℝ^2) :
    fderiv ℝ (fun x' ↦ f (wallChartInverse d x')) x v =
      fderiv ℝ f (wallChartInverse d x) (wallChartInverseLinear v) := by
  have h := (hf.hasFDerivAt.comp x (hasFDerivAt_wallChartInverse d x)).fderiv
  rw [show (fun x' ↦ f (wallChartInverse d x')) = f ∘ wallChartInverse d from rfl, h]
  rfl

/-- **The chart carries the meridional velocity to the velocity of the wall system.** If near the
wall point `w(p)` the stream function `ψ` of the wall system is `φ ∘ w⁻¹`, then the wall velocity
`(-ψ_y + ψ / (1 - y), ψ_x)` at `w(p)` is the image `(u^z, -u^r)` of the meridional velocity
`(u^r, u^z) = (-φ_z, φ_r + φ / r)` at `p`. -/
theorem rescaledVelocity_wallChart_eq {φ ψ : ℝ^2 → ℝ} {d : ℝ} {p : ℝ^2}
    (hφ : DifferentiableAt ℝ φ p)
    (hψ : ψ =ᶠ[𝓝 (wallChart d p)] fun x ↦ φ (wallChartInverse d x)) :
    rescaledVelocity 1 ψ (wallChart d p) = wallChartLinear (WithLp.toLp 2
      ![-(∂[(1 : Fin 2)] φ) p, (∂[(0 : Fin 2)] φ) p + φ p / p 0]) := by
  have hinv := wallChartInverse_wallChart d p
  have hφ' : DifferentiableAt ℝ φ (wallChartInverse d (wallChart d p)) := by rwa [hinv]
  have h0 : (∂[(0 : Fin 2)] ψ) (wallChart d p) = (∂[(1 : Fin 2)] φ) p := by
    rw [partialDeriv_congr_nhds 0 hψ]
    simp only [PDE.partialDeriv]
    rw [fderiv_comp_wallChartInverse_apply hφ', hinv, wallChartInverseLinear_apply]
    congr 1
    ext i
    fin_cases i <;> simp
  have h1 : (∂[(1 : Fin 2)] ψ) (wallChart d p) = -(∂[(0 : Fin 2)] φ) p := by
    rw [partialDeriv_congr_nhds 1 hψ]
    simp only [PDE.partialDeriv]
    rw [fderiv_comp_wallChartInverse_apply hφ', hinv, wallChartInverseLinear_apply,
      ← map_neg]
    congr 1
    ext i
    fin_cases i <;> simp
  have hv : ψ (wallChart d p) = φ p := by rw [hψ.eq_of_nhds, hinv]
  have hr : radius 1 (wallChart d p) = p 0 := by simp [radius, wallChart]
  rw [wallChartLinear_apply]
  simp only [rescaledVelocity, h0, h1, hv, hr]
  ext i
  fin_cases i
  · simp
    ring
  · simp

/-! ### The cell lift in the wall chart -/

/-- The cutoffs `ζ(z - d) η(r²)` of the cell profile at the meridian point `q`. -/
def cellCutoff (d : ℝ) (q : ℝ^2) : ℝ :=
  axialCellCutoff (q 1 - d) * axisCutoff (q 0 ^ 2)

/-- **The cell lift in the wall chart** near a point of positive radius, for every field. -/
theorem eventually_cellLift_eq_wallChart {p : ℝ^2} (hp : 0 < p 0) :
    ∀ᶠ q in 𝓝 p, ∀ f : ℝ^2 → ℝ,
      cellLift f q = cellCutoff (periodShift (p 1)) q * f (wallChart (periodShift (p 1)) q) := by
  have hpos : ∀ᶠ q in 𝓝 p, 0 < q 0 :=
    (proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.continuousAt.eventually (lt_mem_nhds hp)
  filter_upwards [eventually_cellLift_eq p, hpos] with q hq hq0 f
  rw [hq f, Real.sqrt_sq hq0.le, cellCutoff, wallChart]
  ring

/-- The cell lift vanishes near the axis, for `r² ≤ 1/16`. -/
theorem cellLift_eq_zero_of_sq_le (f : ℝ^2 → ℝ) {q : ℝ^2} (hq : q 0 ^ 2 ≤ 1 / 16) :
    cellLift f q = 0 := by
  simp [cellLift, periodizeZ, cellProfile, axisCutoff_eq_zero hq]

/-- Near a point whose wall point lies in the disk of radius `1/8`, the cutoffs are one. -/
theorem eventually_cellCutoff_eq_one {p : ℝ^2}
    (hp : ‖wallChart (periodShift (p 1)) p‖ < 1 / 8) :
    ∀ᶠ q in 𝓝 p, cellCutoff (periodShift (p 1)) q = 1 := by
  set d := periodShift (p 1)
  have h0 : |p 1 - d| < 1 / 8 := by
    have := (PiLp.norm_apply_le (p := 2) (wallChart d p) 0).trans_lt hp
    simpa [wallChart] using this
  have h1 : 1 - p 0 < 1 / 8 := by
    have h := (PiLp.norm_apply_le (p := 2) (wallChart d p) 1).trans_lt hp
    rw [Real.norm_eq_abs] at h
    have := (le_abs_self _).trans_lt h
    simpa [wallChart] using this
  have hopen : IsOpen {q : ℝ^2 | |q 1 - d| < 1 / 2 ∧ 1 / 2 < q 0} :=
    (isOpen_lt (continuous_abs.comp ((proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.sub
      continuous_const)) continuous_const).inter
      (isOpen_lt continuous_const (proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous)
  filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with q hq
  rw [cellCutoff, axialCellCutoff_eq_one hq.1.le, axisCutoff_eq_one (by nlinarith [hq.2]),
    one_mul]

/-- At a point whose representative `z - d` is `-1` the cutoff vanishes. -/
theorem cellCutoff_eq_zero {d : ℝ} {q : ℝ^2} (hq : 3 / 4 ≤ |q 1 - d|) : cellCutoff d q = 0 := by
  rw [cellCutoff, axialCellCutoff_eq_zero hq, zero_mul]

/-- The open region `{y > 0, |x| > 1/16}` of the closed upper half-plane beyond the supports. -/
theorem isOpen_beyondSupport : IsOpen {x : ℝ^2 | 0 < x 1 ∧ 1 / 16 < ‖x‖} :=
  (isOpen_lt continuous_const (proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).inter
    (isOpen_lt continuous_const continuous_norm)

/-- **The lift vanishes near a point whose wall point is beyond the supports.** -/
theorem eventually_cellLift_eq_zero {f : ℝ^2 → ℝ}
    (hf : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 16 ≤ ‖x‖ → f x = 0) {p : ℝ^2} (hp : 0 < p 0)
    (hw : wallChart (periodShift (p 1)) p ∈ {x : ℝ^2 | 0 < x 1 ∧ 1 / 16 < ‖x‖}) :
    cellLift f =ᶠ[𝓝 p] fun _ ↦ 0 := by
  filter_upwards [eventually_cellLift_eq_wallChart hp,
    (continuous_wallChart _).continuousAt.preimage_mem_nhds
      (isOpen_beyondSupport.mem_nhds hw)] with q hq hqU
  rw [hq f, hf _ hqU.1.le hqU.2.le, mul_zero]

/-! ### The fields of the cylinder -/

/-- **The axisymmetric fields of a solution near the wall**: the swirl `cellLift a / r` of the
angular momentum `a`, the angular vorticity `r cellLift ω` and the angular stream functions `φ`. -/
def liftFields (P : VorticityStreamFields) (a : ℝ^2 → ℝ → ℝ) (φ : ℝ → ℝ^2 → ℝ) :
    AxisymmetricFields where
  swirl p t := cellLift (fun x ↦ a x t) p / p 0
  vorticity p t := p 0 * cellLift (fun x ↦ P.vorticity x t) p
  stream p t := φ t p

variable {P : VorticityStreamFields} {a : ℝ^2 → ℝ → ℝ} {φ : ℝ → ℝ^2 → ℝ}

/-- Away from the axis `r = 0` the angular momentum `r u^θ` of the lifted fields is the cell lift of
`a`. -/
theorem liftFields_angularMomentum_eq (t : ℝ) {q : ℝ^2} (hq : q 0 ≠ 0) :
    (liftFields P a φ).angularMomentum t q = cellLift (fun x ↦ a x t) q := by
  simp only [AxisymmetricFields.angularMomentum, liftFields]
  field_simp

/-- Away from the axis `r = 0` the scaled vorticity `ω^θ / r` of the lifted fields is the cell lift
of the vorticity of the solution near the wall. -/
theorem liftFields_scaledVorticity_eq (t : ℝ) {q : ℝ^2} (hq : q 0 ≠ 0) :
    (liftFields P a φ).scaledVorticity t q = cellLift (fun x ↦ P.vorticity x t) q := by
  simp only [AxisymmetricFields.scaledVorticity, liftFields]
  field_simp

/-- Near a point of positive radius the angular momentum is the lift of `a`. -/
theorem eventually_liftFields_angularMomentum_eq {p : ℝ^2} (hp : 0 < p 0) (t : ℝ) :
    (liftFields P a φ).angularMomentum t =ᶠ[𝓝 p] cellLift (fun x ↦ a x t) := by
  filter_upwards [(proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.continuousAt.eventually
    (lt_mem_nhds hp)] with q hq
  exact liftFields_angularMomentum_eq t hq.ne'

/-- Near a point of positive radius the scaled vorticity is the lift of `ω`. -/
theorem eventually_liftFields_scaledVorticity_eq {p : ℝ^2} (hp : 0 < p 0) (t : ℝ) :
    (liftFields P a φ).scaledVorticity t =ᶠ[𝓝 p] cellLift (fun x ↦ P.vorticity x t) := by
  filter_upwards [(proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.continuousAt.eventually
    (lt_mem_nhds hp)] with q hq
  exact liftFields_scaledVorticity_eq t hq.ne'

/-- The vanishing of the slices beyond the disk of radius `1/16`. -/
theorem HasWallSlicesOn.eq_zero {k : ℕ} {α : ℝ≥0} {Tp : ℝ≥0∞} (h : HasWallSlicesOn k α P Tp)
    {t : ℝ} (ht : t ∈ lifeSpan Tp) {x : ℝ^2} (hx : 0 ≤ x 1) (hxr : 1 / 16 ≤ ‖x‖) :
    P.vorticity x t = 0 ∧ P.temperature x t = 0 := by
  obtain ⟨ρ, hρ, hs⟩ := h t ht
  exact (hs t ⟨ht.1, le_rfl⟩).support x hx (by linarith)

/-- A `2`-periodic function in `z` is invariant under the translations by multiples of `2`. -/
theorem eq_of_isStreamFunction_periodic {ψ : ℝ^2 → ℝ}
    (hψ : ∀ x, ψ (axialTranslate 2 x) = ψ x) (n : ℤ) (x : ℝ^2) :
    ψ (x + single 1 ((n : ℝ) * 2)) = ψ x := by
  have hper : Function.Periodic (fun z : ℝ ↦ ψ (x + single 1 z)) 2 := fun z ↦ by
    have h := hψ (x + single 1 z)
    simp only [axialTranslate] at h
    have he : x + single (1 : Fin 2) (z + 2) = x + single 1 z + single 1 2 := by
      ext i
      fin_cases i <;> simp
      ring
    change ψ (x + single 1 (z + 2)) = ψ (x + single 1 z)
    rw [he]
    exact h
  have h := hper.int_mul n 0
  have h0 : x + single (1 : Fin 2) (0 : ℝ) = x := by
    ext i
    fin_cases i <;> simp
  simp only [zero_add] at h
  rw [h, h0]

/-- The rescaled domain at the scale one is open. -/
theorem isOpen_rescaledDomain_one : IsOpen (rescaledDomain 1) := by
  have h0 : Continuous (fun x : ℝ^2 ↦ x 0) := (proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
  have h1 : Continuous (fun x : ℝ^2 ↦ x 1) := (proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
  exact (isOpen_lt (continuous_abs.comp h0) continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))

/-- **The wall stream is the physical stream in the chart** near a wall point of the rescaled
domain. -/
theorem eventually_streamFunction_eq {ψ φ' : ℝ^2 → ℝ}
    (hφ : ∀ x, φ' (axialTranslate 2 x) = φ' x)
    (heq : EqOn ψ (fun x ↦ φ' (physicalPoint 1 x)) (closedRescaledCell 1)) {p : ℝ^2}
    (hp : wallChart (periodShift (p 1)) p ∈ rescaledDomain 1) :
    ψ =ᶠ[𝓝 (wallChart (periodShift (p 1)) p)]
      fun x ↦ φ' (wallChartInverse (periodShift (p 1)) x) := by
  obtain ⟨n, hn⟩ := exists_periodShift_eq (p 1)
  filter_upwards [isOpen_rescaledDomain_one.mem_nhds hp] with x hx
  have hcell : x ∈ closedRescaledCell 1 := ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  have hinv : wallChartInverse (periodShift (p 1)) x =
      physicalPoint 1 x + single 1 ((n : ℝ) * 2) := by
    rw [← hn]
    ext i
    fin_cases i <;> simp [wallChartInverse, physicalPoint]
  rw [heq hcell, hinv, eq_of_isStreamFunction_periodic hφ]

/-! ### The equations on the meridian -/

section Equations

variable {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {k : ℕ} {α : ℝ≥0}

/-- The wall point of a meridian point lies in the open upper half-plane. -/
theorem wallChart_apply_one_pos {p : ℝ^2} (hp : p ∈ meridian) (d : ℝ) : 0 < wallChart d p 1 := by
  have h : wallChart d p 1 = 1 - p 0 := by simp [wallChart]
  rw [h]
  linarith [hp.2]

/-- A wall point in the disk of radius `1/8` lies in the rescaled domain. -/
theorem mem_rescaledDomain_of_norm_lt {x : ℝ^2} (hx : 0 < x 1) (hn : ‖x‖ < 1 / 8) :
    x ∈ rescaledDomain 1 := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 1
  refine ⟨by norm_num; linarith, hx, by norm_num; linarith [(le_abs_self (x 1)).trans h1]⟩

/-- The angular momentum of a solution vanishes where the temperature does. -/
theorem eq_zero_of_temperature {t : ℝ} {x : ℝ^2} (hsq : P.temperature x t = a x t ^ 2)
    (h0 : P.temperature x t = 0) : a x t = 0 := by
  rw [hsq] at h0
  exact pow_eq_zero_iff two_ne_zero |>.1 h0

/-- **The swirl equation** `∂_t(r u^θ) + (u^r, u^z) · ∇(r u^θ) = 0` on the meridian. -/
theorem liftFields_swirl_equation (hslices : HasWallSlicesOn k α P Tp)
    (hv : IsWallParticleField P v Tp)
    (ha_sq : ∀ t ∈ lifeSpan Tp, ∀ x : ℝ^2, 0 ≤ x 1 → P.temperature x t = a x t ^ 2)
    (ha_slice : ∀ t ∈ lifeSpan Tp, ContDiff ℝ 1 (fun x ↦ a x t))
    (ha_deriv : ∀ t ∈ lifeSpan Tp, ∀ x,
      HasDerivAt (fun s ↦ a x s) (-(fderiv ℝ (fun y ↦ a y t) x) (v t x)) t)
    (hφ_diff : ∀ t ∈ lifeSpan Tp, Differentiable ℝ (φ t))
    (hφ_per : ∀ t ∈ lifeSpan Tp, ∀ x, φ t (axialTranslate 2 x) = φ t x)
    (hφ_eq : ∀ t ∈ lifeSpan Tp, EqOn (fun x ↦ P.streamFunction x t)
      (fun x ↦ φ t (physicalPoint 1 x)) (closedRescaledCell 1))
    {p : ℝ^2} (hp : p ∈ meridian) {t : ℝ} (ht : t ∈ lifeSpan Tp) :
    deriv (fun s ↦ (liftFields P a φ).angularMomentum s p) t +
      advectiveDerivative ((liftFields P a φ).meridionalVelocity t)
        ((liftFields P a φ).angularMomentum t) p = 0 := by
  set F := liftFields P a φ
  set d := periodShift (p 1)
  set x₀ := wallChart d p with hx₀
  have hp0 : 0 < p 0 := hp.1
  have hchart := eventually_cellLift_eq_wallChart hp0
  have hAM : ∀ s, F.angularMomentum s p = cellCutoff d p * a x₀ s := fun s ↦ by
    rw [liftFields_angularMomentum_eq s hp0.ne', hchart.self_of_nhds]
  have hy0 : 0 < x₀ 1 := wallChart_apply_one_pos hp d
  have hvan : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 16 ≤ ‖x‖ → a x t = 0 := fun x hx hxr ↦
    eq_zero_of_temperature (ha_sq t ht x hx) (hslices.eq_zero ht hx hxr).2
  by_cases hA : ‖x₀‖ < 1 / 8
  -- the wall point is in the disk of radius `1/8`: the cutoffs are one, `r u^θ = a ∘ w` near `p`,
  -- and the equation is the transport of `a` by the particle field, read in the chart
  · have hc1 := eventually_cellCutoff_eq_one hA
    have hAMt : F.angularMomentum t =ᶠ[𝓝 p] fun q ↦ a (wallChart d q) t := by
      filter_upwards [eventually_liftFields_angularMomentum_eq hp0 t, hchart, hc1] with q h1 h2 h3
      rw [h1, h2, h3, one_mul]
    have hcp : cellCutoff d p = 1 := hc1.self_of_nhds
    have hderiv : deriv (fun s ↦ F.angularMomentum s p) t =
        -(fderiv ℝ (fun y ↦ a y t) x₀) (v t x₀) := by
      have : (fun s ↦ F.angularMomentum s p) = fun s ↦ a x₀ s :=
        funext fun s ↦ by rw [hAM s, hcp, one_mul]
      rw [this]
      exact (ha_deriv t ht x₀).deriv
    have hdom : x₀ ∈ rescaledDomain 1 := mem_rescaledDomain_of_norm_lt hy0 hA
    have hψ := eventually_streamFunction_eq (hφ_per t ht) (hφ_eq t ht) hdom
    have hvel := rescaledVelocity_wallChart_eq ((hφ_diff t ht) p) hψ
    have hveq : v t x₀ = rescaledVelocity 1 (fun q ↦ P.streamFunction q t) x₀ :=
      hv.eq_velocity t ht x₀ hy0.le (by linarith)
    have hadv : advectiveDerivative (F.meridionalVelocity t) (F.angularMomentum t) p =
        fderiv ℝ (fun y ↦ a y t) x₀ (v t x₀) := by
      rw [PDE.advectiveDerivative, hAMt.fderiv_eq,
        fderiv_comp_wallChart_apply ((ha_slice t ht).differentiable one_ne_zero _), hveq, hvel]
      rfl
    rw [hderiv, hadv]
    ring
  -- the wall point is beyond the support: `a` vanishes near it at the time `t`, so the time
  -- derivative and the gradient of `r u^θ` vanish at `p`
  · have hU : x₀ ∈ {x : ℝ^2 | 0 < x 1 ∧ 1 / 16 < ‖x‖} := ⟨hy0, by linarith⟩
    have hzero := eventually_cellLift_eq_zero (f := fun x ↦ a x t)
      (fun x hx hxr ↦ hvan x hx hxr) hp0 hU
    have hAMt : F.angularMomentum t =ᶠ[𝓝 p] fun _ ↦ 0 :=
      (eventually_liftFields_angularMomentum_eq hp0 t).trans hzero
    have hfd : fderiv ℝ (fun y ↦ a y t) x₀ = 0 := by
      have hev : (fun y ↦ a y t) =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
        filter_upwards [isOpen_beyondSupport.mem_nhds hU] with y hy
        exact hvan y hy.1.le hy.2.le
      rw [hev.fderiv_eq]
      exact fderiv_const_apply _
    have hderiv : deriv (fun s ↦ F.angularMomentum s p) t = 0 := by
      have : (fun s ↦ F.angularMomentum s p) = fun s ↦ cellCutoff d p * a x₀ s := funext hAM
      rw [this, ((ha_deriv t ht x₀).const_mul (cellCutoff d p)).deriv, hfd]
      simp
    rw [hderiv, PDE.advectiveDerivative, hAMt.fderiv_eq]
    simp

/-- `w` maps the direction `e_z` to `e_x`. -/
theorem wallChartLinear_single_one :
    wallChartLinear (single (1 : Fin 2) (1 : ℝ)) = single (0 : Fin 2) (1 : ℝ) := by
  rw [wallChartLinear_apply]
  ext i
  fin_cases i <;> simp

/-- **The vorticity equation** `∂_t(ω^θ/r) + (u^r, u^z) · ∇(ω^θ/r) = r⁻⁴ ∂_z((r u^θ)²)` on the
meridian. -/
theorem liftFields_vorticity_equation (hsol : IsWallSolutionOn P (lifeSpan Tp))
    (hk : 2 ≤ k) (hslices : HasWallSlicesOn k α P Tp)
    (ha_sq : ∀ t ∈ lifeSpan Tp, ∀ x : ℝ^2, 0 ≤ x 1 → P.temperature x t = a x t ^ 2)
    (hφ_diff : ∀ t ∈ lifeSpan Tp, Differentiable ℝ (φ t))
    (hφ_per : ∀ t ∈ lifeSpan Tp, ∀ x, φ t (axialTranslate 2 x) = φ t x)
    (hφ_eq : ∀ t ∈ lifeSpan Tp, EqOn (fun x ↦ P.streamFunction x t)
      (fun x ↦ φ t (physicalPoint 1 x)) (closedRescaledCell 1))
    {p : ℝ^2} (hp : p ∈ meridian) {t : ℝ} (ht : t ∈ lifeSpan Tp) :
    deriv (fun s ↦ (liftFields P a φ).scaledVorticity s p) t +
        advectiveDerivative ((liftFields P a φ).meridionalVelocity t)
          ((liftFields P a φ).scaledVorticity t) p =
      (∂[(1 : Fin 2)] (fun q ↦ (liftFields P a φ).angularMomentum t q ^ 2)) p / p 0 ^ 4 := by
  set F := liftFields P a φ
  set d := periodShift (p 1)
  set x₀ := wallChart d p with hx₀
  have hp0 : 0 < p 0 := hp.1
  have hchart := eventually_cellLift_eq_wallChart hp0
  have hSV : ∀ s, F.scaledVorticity s p = cellCutoff d p * P.vorticity x₀ s := fun s ↦ by
    rw [liftFields_scaledVorticity_eq s hp0.ne', hchart.self_of_nhds]
  have hy0 : 0 < x₀ 1 := wallChart_apply_one_pos hp d
  have hω : ContDiff ℝ 1 (fun y ↦ P.vorticity y t) :=
    (hslices.contDiff_vorticity ht).of_le (by exact_mod_cast (by omega : 1 ≤ k))
  have hθ : ContDiff ℝ 1 (fun y ↦ P.temperature y t) :=
    (hslices.contDiff_temperature ht).of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  have hvanω : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 16 ≤ ‖x‖ → P.vorticity x t = 0 := fun x hx hxr ↦
    (hslices.eq_zero ht hx hxr).1
  have hvanθ : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 16 ≤ ‖x‖ → P.temperature x t = 0 := fun x hx hxr ↦
    (hslices.eq_zero ht hx hxr).2
  have hvana : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 16 ≤ ‖x‖ → a x t = 0 := fun x hx hxr ↦
    eq_zero_of_temperature (ha_sq t ht x hx) (hvanθ x hx hxr)
  have hr : radius 1 x₀ = p 0 := by simp [hx₀, radius, wallChart]
  by_cases hA : ‖x₀‖ < 1 / 8
  -- the wall point is in the disk of radius `1/8`: near `p`, `ω^θ/r = ω ∘ w` and
  -- `(r u^θ)² = θ ∘ w`, the chart carries `∂_z` to `∂_x`, and the equation is the vorticity
  -- equation of the wall system at `w(p)`
  · have hc1 := eventually_cellCutoff_eq_one hA
    have hcp : cellCutoff d p = 1 := hc1.self_of_nhds
    have hSVt : F.scaledVorticity t =ᶠ[𝓝 p] fun q ↦ P.vorticity (wallChart d q) t := by
      filter_upwards [eventually_liftFields_scaledVorticity_eq hp0 t, hchart, hc1] with q h1 h2 h3
      rw [h1, h2, h3, one_mul]
    have hlt1 : ∀ᶠ q in 𝓝 p, q 0 < 1 :=
      (proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.continuousAt.eventually (gt_mem_nhds hp.2)
    have hsq : (fun q ↦ F.angularMomentum t q ^ 2) =ᶠ[𝓝 p]
        fun q ↦ P.temperature (wallChart d q) t := by
      filter_upwards [eventually_liftFields_angularMomentum_eq hp0 t, hchart, hc1, hlt1]
        with q h1 h2 h3 h4
      rw [h1, h2, h3, one_mul, ha_sq t ht _ (by simp [wallChart]; linarith)]
    have hderiv : deriv (fun s ↦ F.scaledVorticity s p) t = deriv (fun s ↦ P.vorticity x₀ s) t := by
      congr 1
      funext s
      rw [hSV s, hcp, one_mul]
    have hdom : x₀ ∈ rescaledDomain 1 := mem_rescaledDomain_of_norm_lt hy0 hA
    have hψ := eventually_streamFunction_eq (hφ_per t ht) (hφ_eq t ht) hdom
    have hvel := rescaledVelocity_wallChart_eq ((hφ_diff t ht) p) hψ
    have hadv : advectiveDerivative (F.meridionalVelocity t) (F.scaledVorticity t) p =
        advectiveDerivative (rescaledVelocity 1 (fun q ↦ P.streamFunction q t))
          (fun y ↦ P.vorticity y t) x₀ := by
      rw [PDE.advectiveDerivative, hSVt.fderiv_eq,
        fderiv_comp_wallChart_apply (hω.differentiable one_ne_zero _), PDE.advectiveDerivative,
        hvel]
      rfl
    have hrhs : (∂[(1 : Fin 2)] (fun q ↦ F.angularMomentum t q ^ 2)) p =
        (∂[(0 : Fin 2)] (fun y ↦ P.temperature y t)) x₀ := by
      rw [partialDeriv_congr_nhds 1 hsq]
      simp only [PDE.partialDeriv]
      rw [fderiv_comp_wallChart_apply (hθ.differentiable one_ne_zero _),
        wallChartLinear_single_one]
    have heq := hsol.vorticity_equation t ht x₀ hdom
    rw [hderiv, hadv, hrhs, ← hr]
    exact heq
  -- the wall point is beyond the supports: `ω` and `a` vanish near it at the time `t`, so the
  -- spatial terms vanish at `p`
  · have hU : x₀ ∈ {x : ℝ^2 | 0 < x 1 ∧ 1 / 16 < ‖x‖} := ⟨hy0, by linarith⟩
    have hSVt : F.scaledVorticity t =ᶠ[𝓝 p] fun _ ↦ 0 :=
      (eventually_liftFields_scaledVorticity_eq hp0 t).trans
        (eventually_cellLift_eq_zero (fun x hx hxr ↦ hvanω x hx hxr) hp0 hU)
    have hAMt : F.angularMomentum t =ᶠ[𝓝 p] fun _ ↦ 0 :=
      (eventually_liftFields_angularMomentum_eq hp0 t).trans
        (eventually_cellLift_eq_zero (f := fun x ↦ a x t) (fun x hx hxr ↦ hvana x hx hxr) hp0 hU)
    have hsq : (fun q ↦ F.angularMomentum t q ^ 2) =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [hAMt] with q hq
      rw [hq]
      ring
    -- the time derivative vanishes too: inside the rescaled domain by the vorticity equation of
    -- the wall system, whose other terms vanish; outside it the cutoff in `z` is zero
    have hderiv : deriv (fun s ↦ F.scaledVorticity s p) t = 0 := by
      have hfun : (fun s ↦ F.scaledVorticity s p) = fun s ↦ cellCutoff d p * P.vorticity x₀ s :=
        funext hSV
      rw [hfun, deriv_const_mul _ (hsol.regularity.vorticity_differentiableAt_time ht)]
      by_cases hdom : x₀ ∈ rescaledDomain 1
      · have hevω : (fun y ↦ P.vorticity y t) =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
          filter_upwards [isOpen_beyondSupport.mem_nhds hU] with y hy
          exact hvanω y hy.1.le hy.2.le
        have hevθ : (fun y ↦ P.temperature y t) =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
          filter_upwards [isOpen_beyondSupport.mem_nhds hU] with y hy
          exact hvanθ y hy.1.le hy.2.le
        have heq := hsol.vorticity_equation t ht x₀ hdom
        rw [PDE.advectiveDerivative, hevω.fderiv_eq, partialDeriv_congr_nhds 0 hevθ] at heq
        have h0 : deriv (fun s ↦ P.vorticity x₀ s) t = 0 := by
          simpa using heq
        rw [h0, mul_zero]
      · have h0 : 3 / 4 ≤ |p 1 - d| := by
          have hx0 : x₀ 0 = p 1 - d := by simp [hx₀, wallChart]
          have hmem := sub_periodShift_mem (p 1)
          by_contra hlt
          push Not at hlt
          refine hdom ⟨?_, hy0, ?_⟩
          · rw [hx0]
            norm_num
            exact lt_of_lt_of_le hlt (by norm_num)
          · have : x₀ 1 = 1 - p 0 := by simp [hx₀, wallChart]
            rw [this]
            norm_num
            linarith [hp.1]
        rw [cellCutoff_eq_zero h0, zero_mul]
    rw [hderiv, PDE.advectiveDerivative, hSVt.fderiv_eq, partialDeriv_congr_nhds 1 hsq]
    simp

end Equations

/-- On the meridian the source of the physical stream is the angular vorticity of the lift. -/
theorem meridianVorticity_weightedReflection_eq (n : ℕ) (f : ℝ^2 → ℝ) {p : ℝ^2}
    (hp : p ∈ meridian) :
    meridianVorticity (periodizeZ two_pos (cellProfile 1 (weightedReflectionFun 1 n f))) p =
      p 0 * cellLift f p := by
  simp only [meridianVorticity, cellLift, periodizeZ, cellProfile, div_one,
    Real.sqrt_sq hp.1.le]
  rw [weightedReflectionFun_eq_of_nonneg 1 n f _ (by simp; linarith [hp.2])]

/-- **The stream equation** on the meridian. -/
theorem liftFields_stream_equation {n : ℕ} {t : ℝ}
    (hst : IsStreamFunction 2 (meridianVorticity (periodizeZ two_pos (cellProfile 1
      (weightedReflectionFun 1 n (fun x ↦ P.vorticity x t))))) (φ t))
    {p : ℝ^2} (hp : p ∈ meridian) :
    -(laplacian (fun q ↦ (liftFields P a φ).stream q t) p +
        (∂[(0 : Fin 2)] (fun q ↦ (liftFields P a φ).stream q t)) p / p 0) +
      (liftFields P a φ).stream p t / p 0 ^ 2 = (liftFields P a φ).vorticity p t := by
  have h := hst.equation hp
  rw [meridianVorticity_weightedReflection_eq n _ hp] at h
  simp only [streamOperator] at h
  change -(laplacian (φ t) p + (∂[(0 : Fin 2)] (φ t)) p / p 0) + φ t p / p 0 ^ 2 =
    p 0 * cellLift (fun x ↦ P.vorticity x t) p
  rw [← h]
  ring

/-! ### Regularity and symmetry -/

/-- The swirl `cellLift a / r` is jointly `C¹`: off the axis as a quotient, near the axis because
the lift vanishes for `r² ≤ 1/16`. -/
theorem contDiffOn_liftFields_swirl {I : Set ℝ}
    (ha : ContDiffOn ℝ 1 (fun xt : ℝ^2 × ℝ ↦ a xt.1 xt.2) (univ ×ˢ I)) :
    ContDiffOn ℝ 1 (fun pt : ℝ^2 × ℝ ↦ (liftFields P a φ).swirl pt.1 pt.2) (univ ×ˢ I) := by
  have hL := contDiffOn_cellLift ha
  have h0 : ContDiff ℝ 1 (fun pt : ℝ^2 × ℝ ↦ pt.1 0) :=
    ((proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.comp contDiff_fst)
  rintro ⟨p₀, t₀⟩ hpt
  by_cases hp : p₀ 0 ^ 2 < 1 / 16
  · have hz : (fun pt : ℝ^2 × ℝ ↦ (liftFields P a φ).swirl pt.1 pt.2) =ᶠ[𝓝 (p₀, t₀)]
        fun _ ↦ 0 := by
      have hc : Continuous (fun pt : ℝ^2 × ℝ ↦ pt.1 0 ^ 2) := (h0.continuous).pow 2
      filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hp)] with pt hpt'
      simp only [Set.mem_preimage, Set.mem_Iio] at hpt'
      simp [liftFields, cellLift_eq_zero_of_sq_le _ hpt'.le]
    exact contDiffWithinAt_const.congr_of_eventuallyEq (nhdsWithin_le_nhds hz) hz.eq_of_nhds
  · push Not at hp
    have hne : p₀ 0 ≠ 0 := by
      intro h
      rw [h] at hp
      norm_num at hp
    exact (hL _ hpt).div h0.contDiffAt.contDiffWithinAt hne

/-- The angular vorticity `r cellLift ω` is jointly `C¹`. -/
theorem contDiffOn_liftFields_vorticity {I : Set ℝ}
    (hω : ContDiffOn ℝ 1 (fun xt : ℝ^2 × ℝ ↦ P.vorticity xt.1 xt.2) (univ ×ˢ I)) :
    ContDiffOn ℝ 1 (fun pt : ℝ^2 × ℝ ↦ (liftFields P a φ).vorticity pt.1 pt.2) (univ ×ˢ I) :=
  ((proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffOn.mul
    (contDiffOn_cellLift hω)

/-- The lift at a point is the cutoff times the field at the wall point, at every time. -/
theorem cellLift_eq_mul (p : ℝ^2) (f : ℝ^2 → ℝ) :
    cellLift f p = axialCellCutoff (p 1 - periodShift (p 1)) * (axisCutoff (p 0 ^ 2) *
      f (WithLp.toLp 2 ![p 1 - periodShift (p 1), 1 - Real.sqrt (p 0 ^ 2)])) :=
  (eventually_cellLift_eq p).self_of_nhds f

/-! ### The solution of the cylinder -/

section Solution

variable {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {k : ℕ} {α : ℝ≥0}

/-- The classical class restricts to fewer times. -/
theorem IsClassicalAxisymmetricSolutionOn.mono {F : AxisymmetricFields} {s t : Set ℝ}
    (h : IsClassicalAxisymmetricSolutionOn F s) (hts : t ⊆ s) :
    IsClassicalAxisymmetricSolutionOn F t where
  regularity := ⟨h.regularity.1.mono (prod_mono subset_rfl hts),
    h.regularity.2.1.mono (prod_mono subset_rfl hts), fun τ hτ ↦ h.regularity.2.2 τ (hts hτ)⟩
  differentiableAt_time p τ hτ := h.differentiableAt_time p τ (hts hτ)
  odd_radius τ hτ := h.odd_radius τ (hts hτ)
  swirl_equation p hp τ hτ := h.swirl_equation p hp τ (hts hτ)
  vorticity_equation p hp τ hτ := h.vorticity_equation p hp τ (hts hτ)
  stream_equation p hp τ hτ := h.stream_equation p hp τ (hts hτ)
  stream_boundary p τ hτ := h.stream_boundary p τ (hts hτ)
  periodic p τ hτ := h.periodic p τ (hts hτ)

/-- **The lifted fields solve the inviscid, unforced 3D axisymmetric Euler equations with swirl
in a periodic cylinder with a solid wall** on the life span of the solution near the wall,
for an angular momentum `a` with `θ = a²` transported by the
particle field and physical stream functions `φ(t)` of the slices. -/
theorem isClassicalAxisymmetricSolutionOn_liftFields (hsol : IsWallSolutionOn P (lifeSpan Tp))
    (hk : 2 ≤ k) (hslices : HasWallSlicesOn k α P Tp) (hv : IsWallParticleField P v Tp)
    (ha_sq : ∀ t ∈ lifeSpan Tp, ∀ x : ℝ^2, 0 ≤ x 1 → P.temperature x t = a x t ^ 2)
    (ha : ContDiffOn ℝ 1 (fun xt : ℝ^2 × ℝ ↦ a xt.1 xt.2) (univ ×ˢ lifeSpan Tp))
    (ha_slice : ∀ t ∈ lifeSpan Tp, ContDiff ℝ 1 (fun x ↦ a x t))
    (ha_deriv : ∀ t ∈ lifeSpan Tp, ∀ x,
      HasDerivAt (fun s ↦ a x s) (-(fderiv ℝ (fun y ↦ a y t) x) (v t x)) t)
    {n : ℕ}
    (hφ : ∀ t ∈ lifeSpan Tp, ContDiff ℝ 3 (φ t) ∧
      (∀ p, φ t (coordinateReflection 0 p) = -φ t p) ∧
      IsStreamFunction 2 (meridianVorticity (periodizeZ two_pos (cellProfile 1
        (weightedReflectionFun 1 n (fun x ↦ P.vorticity x t))))) (φ t) ∧
      EqOn (fun x ↦ P.streamFunction x t) (fun x ↦ φ t (physicalPoint 1 x))
        (closedRescaledCell 1)) :
    IsClassicalAxisymmetricSolutionOn (liftFields P a φ) (lifeSpan Tp) := by
  have hφ_diff : ∀ t ∈ lifeSpan Tp, Differentiable ℝ (φ t) := fun t ht ↦
    (hφ t ht).1.differentiable (by norm_num)
  have hφ_per : ∀ t ∈ lifeSpan Tp, ∀ x, φ t (axialTranslate 2 x) = φ t x := fun t ht ↦
    (hφ t ht).2.2.1.periodic
  have hφ_eq := fun t ht ↦ (hφ t ht).2.2.2
  -- the regularity comes from the lifts, the three equations from the lemmas above; what is
  -- left is the differentiability in time, the parity in `r`, the boundary values of the stream
  -- and the period in `z`
  refine
    { regularity := ⟨contDiffOn_liftFields_swirl ha,
        contDiffOn_liftFields_vorticity hsol.regularity.vorticity_contDiffOn,
        fun t ht ↦ (hφ t ht).1⟩
      differentiableAt_time := fun p t ht ↦ ⟨?_, ?_⟩
      odd_radius := fun t ht ↦ ⟨fun p ↦ ?_, fun p ↦ ?_, (hφ t ht).2.1⟩
      swirl_equation := fun p hp t ht ↦ liftFields_swirl_equation hslices hv ha_sq ha_slice
        ha_deriv hφ_diff hφ_per hφ_eq hp ht
      vorticity_equation := fun p hp t ht ↦ liftFields_vorticity_equation hsol hk hslices ha_sq
        hφ_diff hφ_per hφ_eq hp ht
      stream_equation := fun p hp t ht ↦ liftFields_stream_equation (hφ t ht).2.2.1 hp
      stream_boundary := fun p t ht hp ↦ ?_
      periodic := fun p t ht ↦ ⟨?_, ?_, ?_⟩ }
  · have h : (fun s ↦ (liftFields P a φ).swirl p s) = fun s ↦
        axialCellCutoff (p 1 - periodShift (p 1)) * (axisCutoff (p 0 ^ 2) *
          a (WithLp.toLp 2 ![p 1 - periodShift (p 1), 1 - Real.sqrt (p 0 ^ 2)]) s) / p 0 := by
      funext s
      simp only [liftFields]
      rw [cellLift_eq_mul p]
    rw [h]
    exact ((((ha_deriv t ht _).differentiableAt).const_mul _).const_mul _).div_const _
  · have h : (fun s ↦ (liftFields P a φ).vorticity p s) = fun s ↦
        p 0 * (axialCellCutoff (p 1 - periodShift (p 1)) * (axisCutoff (p 0 ^ 2) *
          P.vorticity (WithLp.toLp 2 ![p 1 - periodShift (p 1), 1 - Real.sqrt (p 0 ^ 2)]) s)) := by
      funext s
      simp only [liftFields]
      rw [cellLift_eq_mul p]
    rw [h]
    exact (((hsol.regularity.vorticity_differentiableAt_time ht).const_mul _).const_mul
      _).const_mul _
  · simp only [liftFields, cellLift_coordinateReflection, coordinateReflection_apply_same,
      div_neg]
  · simp only [liftFields, cellLift_coordinateReflection, coordinateReflection_apply_same,
      neg_mul]
  · have hst := (hφ t ht).2.2.1
    change φ t p = 0
    rw [← meridianPoint_coords p]
    rcases hp with h | h
    · rw [h]
      exact hst.wall _
    · rw [h]
      exact hst.axis _
  · simp only [liftFields, cellLift_add]
    simp
  · simp only [liftFields, cellLift_add]
    simp
  · exact (hφ t ht).2.2.1.periodic p

end Solution

/-! ### The lift is in the class of the uniqueness in the cylinder -/

/-- The supports near the wall point hold on fewer times. -/
theorem HasCylinderSupportsOn.mono {F : AxisymmetricFields} {times times' : Set ℝ}
    (h : HasCylinderSupportsOn F times) (hsub : times' ⊆ times) :
    HasCylinderSupportsOn F times' := fun t₀ ht₀ ↦ by
  obtain ⟨ρ, hρ0, hρ, hz⟩ := h t₀ (hsub ht₀)
  exact ⟨ρ, hρ0, hρ, fun t ht ↦ hz t (hsub ht)⟩

/-- The oddness in `z` holds on fewer times. -/
theorem IsAxiallyOddOn.mono {F : AxisymmetricFields} {times times' : Set ℝ}
    (h : IsAxiallyOddOn F times) (hsub : times' ⊆ times) : IsAxiallyOddOn F times' :=
  fun t ht ↦ h t (hsub ht)

/-- The cell profile of a field odd in `x` on the closed upper half-plane is odd in `z` at every
`s ≤ 1`, where it evaluates the field at points `(±z, 1 - √s)` of the closed half-plane. -/
theorem cellProfile_neg_of_isTangentiallyOdd {f : ℝ^2 → ℝ} (hf : IsTangentiallyOdd f) {s : ℝ}
    (hs : s ≤ 1) (z : ℝ) : cellProfile 1 f (s, -z) = -cellProfile 1 f (s, z) := by
  simp only [cellProfile, div_one]
  have hv : (WithLp.toLp 2 ![-z, 1 - Real.sqrt s] : ℝ^2) =
      coordinateReflection 0 (WithLp.toLp 2 ![z, 1 - Real.sqrt s]) := by
    ext i
    fin_cases i <;> simp [coordinateReflection_apply_same]
  have hsq : Real.sqrt s ≤ 1 := by
    have h := Real.sqrt_le_sqrt hs
    rwa [Real.sqrt_one] at h
  rw [hv, hf _ (by simp; linarith), axialCellCutoff, axialCellCutoff, neg_sq]
  ring

/-- **The cell lift of a field odd in `x` on the closed upper half-plane is odd in `z`** at the
points with `r² ≤ 1`. Proof: at the fixed `s = r²` the cell profile is odd in `z`, so its
periodization is. -/
theorem cellLift_axialReflection_of_isTangentiallyOdd {f : ℝ^2 → ℝ} (hf : IsTangentiallyOdd f)
    {p : ℝ^2} (hp : p 0 ^ 2 ≤ 1) : cellLift f (axialReflection p) = -cellLift f p := by
  have h := periodizeZ_neg two_pos (G := fun q : ℝ × ℝ ↦ cellProfile 1 f (p 0 ^ 2, q.2))
    (a := 3 / 4) (fun _ z hz ↦ cellProfile_eq_zero_of_lt f _ z hz) (by norm_num)
    (fun _ z ↦ cellProfile_neg_of_isTangentiallyOdd hf hp z) (p 0 ^ 2) (p 1)
  have e1 : axialReflection p 0 = p 0 := axialReflection_apply_zero p
  have e2 : axialReflection p 1 = -p 1 := by
    simp [axialReflection, coordinateReflection_apply_same]
  simp only [cellLift, e1, e2]
  exact h

/-- **The lifted fields vanish away from the wall point**: on every `[0, t₀]` of the life span the
swirl and the angular vorticity vanish on the cell `|z| ≤ 1` of the closed strip `0 ≤ r ≤ 1`
outside one half-disc of radius `ρ < 1/16` about `(1, 0)`. Proof: there the lifts are the fields
at the wall point `(z, 1 - r)`, at distance at least the radius of the slices. -/
theorem liftFields_hasCylinderSupportsOn {Tp : ℝ≥0∞} {k : ℕ} {α : ℝ≥0}
    (hslices : HasWallSlicesOn k α P Tp)
    (ha_sq : ∀ t ∈ lifeSpan Tp, ∀ x : ℝ^2, 0 ≤ x 1 → P.temperature x t = a x t ^ 2) :
    HasCylinderSupportsOn (liftFields P a φ) (lifeSpan Tp) := by
  intro t₀ ht₀
  obtain ⟨ρ, hρ, hs⟩ := hslices t₀ ht₀
  have hm : (0 : ℝ) < max ρ (1 / 32) := lt_max_of_lt_right (by norm_num)
  refine ⟨max ρ (1 / 32), hm, max_lt hρ (by norm_num), ?_⟩
  intro t ht htt₀ p hp0 hp1 hz hfar
  set x : ℝ^2 := WithLp.toLp 2 ![p 1, 1 - p 0] with hx
  have hx1 : 0 ≤ x 1 := by simp [hx]; linarith
  have hn : ρ ≤ ‖x‖ := by
    have hsq : ‖x‖ ^ 2 = p 1 ^ 2 + (1 - p 0) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [hx]
    have : max ρ (1 / 32) ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    exact (le_max_left _ _).trans this
  have hzero := (hs t ⟨ht.1, htt₀⟩).support x hx1 hn
  have hω8 : ∀ y : ℝ^2, 0 ≤ y 1 → 1 / 8 ≤ ‖y‖ → P.vorticity y t = 0 := fun y hy hyr ↦
    (hslices.eq_zero ht hy (by linarith)).1
  have ha8 : ∀ y : ℝ^2, 0 ≤ y 1 → 1 / 8 ≤ ‖y‖ → a y t = 0 := fun y hy hyr ↦
    eq_zero_of_temperature (ha_sq t ht y hy) (hslices.eq_zero ht hy (by linarith)).2
  have ha : a x t = 0 := eq_zero_of_temperature (ha_sq t ht x hx1) hzero.2
  constructor
  · change cellLift (fun y ↦ a y t) p / p 0 = 0
    rw [cellLift_eq ha8 hp0 hp1 hz]
    change a x t / p 0 = 0
    rw [ha, zero_div]
  · change p 0 * cellLift (fun y ↦ P.vorticity y t) p = 0
    rw [cellLift_eq hω8 hp0 hp1 hz]
    change p 0 * P.vorticity x t = 0
    rw [hzero.1, mul_zero]

/-- **The angular vorticity of the lift is odd in `z`** on the closed strip `0 ≤ r ≤ 1`. Proof:
the vorticity near the wall is odd in `x` on the closed upper half-plane, because its stream
function is (`IsRescaledStream.isTangentiallyOdd`), and for `r² ≤ 1` the lift only reads it
there. -/
theorem liftFields_isAxiallyOddOn {Tp : ℝ≥0∞} {k : ℕ} {α : ℝ≥0}
    (hsol : IsWallSolutionOn P (lifeSpan Tp)) (hslices : HasWallSlicesOn k α P Tp) :
    IsAxiallyOddOn (liftFields P a φ) (lifeSpan Tp) := by
  intro t ht p hp0 hp1
  obtain ⟨ρ, hρ, hs⟩ := hslices t ht
  have hslice := hs t ⟨ht.1, le_rfl⟩
  have hodd : IsTangentiallyOdd (fun x ↦ P.vorticity x t) :=
    (hsol.stream t ht).isTangentiallyOdd hslice.vorticity_holder.1.continuous (by linarith)
      fun y hy hyρ ↦ (hslice.support y hy hyρ).1
  have h := cellLift_axialReflection_of_isTangentiallyOdd hodd (p := p) (by nlinarith)
  change (coordinateReflection 1 p) 0 * cellLift (fun x ↦ P.vorticity x t)
      (coordinateReflection 1 p) = -(p 0 * cellLift (fun x ↦ P.vorticity x t) p)
  rw [show coordinateReflection 1 p = axialReflection p from rfl, h, axialReflection_apply_zero]
  ring

open scoped ContDiff in
/-- **The axisymmetric solution of a solution near the wall, with its data.** Let `P` solve the
physical system near the wall with slices of class `C⁹` and a particle field `v`, from smooth data
`(ω_p, a_p²)` on the closed upper half-plane, `ω_p` odd and `a_p` even in `x` and both vanishing
outside the disk of radius `1/16`. Then there are fields solving the inviscid, unforced 3D
axisymmetric Euler equations with swirl in a periodic cylinder with a solid wall on the life span
of `P`, and smooth data `(u^θ₀, ω^θ₀)` with the symmetry and the
period of `FiniteTimeBlowup`, vanishing within one period at distance at least `1/8` from the wall
point, equal to the fields at time `0` on `0 ≤ r ≤ 1`. On the closed cell `|x| ≤ 1`,
`0 ≤ y ≤ 1` (that is `0 ≤ r ≤ 1`, `|z| ≤ 1`) the angular vorticity is
`ω^θ(1 - y, x) = (1 - y) ω(x, y)`, the temperature is the square of the angular momentum,
`θ(x, y) = ((1 - y) u^θ(1 - y, x))²`, the stream function of the cylinder at `(1 - y, x)` is the
stream function `φ(x, y)` of `P`, and the data are the lifts of `(ω_p, a_p)`:
`(1 - y) u^θ₀(1 - y, x) = a_p(x, y)` and `ω^θ₀(1 - y, x) = (1 - y) ω_p(x, y)`. The fields are in
the class of the uniqueness in the cylinder: supports below `1/16` about the wall point on
compact intervals of times and an angular vorticity odd in `z`. -/
theorem exists_axisymmetricFields {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {k : ℕ} {α : ℝ≥0}
    (hk : 9 ≤ k) (hsol : IsWallSolutionOn P (lifeSpan Tp))
    (hslices : HasWallSlicesOn k α P Tp) (hv : IsWallParticleField P v Tp) (hTp : 0 < Tp)
    {ωp ap : ℝ^2 → ℝ} (hωp : ContDiff ℝ ∞ ωp) (hap : ContDiff ℝ ∞ ap)
    (hωpodd : ∀ x, ωp (coordinateReflection 0 x) = -ωp x)
    (hapeven : ∀ x, ap (coordinateReflection 0 x) = ap x)
    (hsupp : ∀ x : ℝ^2, 1 / 16 ≤ ‖x‖ → ωp x = 0 ∧ ap x = 0)
    (hinit : ∀ x : ℝ^2, 0 ≤ x 1 → P.vorticity x 0 = ωp x ∧ P.temperature x 0 = ap x ^ 2) :
    ∃ (F : AxisymmetricFields) (u₀ ω₀ : ℝ^2 → ℝ),
      IsClassicalAxisymmetricSolutionOn F (lifeSpan Tp) ∧
      HasCylinderSupportsOn F (lifeSpan Tp) ∧ IsAxiallyOddOn F (lifeSpan Tp) ∧
      ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ ω₀ ∧
      IsEvenUnderCoordinateReflection (1 : Fin 2) u₀ ∧
      IsOddUnderCoordinateReflection (1 : Fin 2) ω₀ ∧
      (∀ p : ℝ^2, u₀ (p + EuclideanSpace.single 1 2) = u₀ p ∧
        ω₀ (p + EuclideanSpace.single 1 2) = ω₀ p) ∧
      (∀ p : ℝ^2, |p 1| ≤ 1 → 1 / 64 ≤ (p 0 - 1) ^ 2 + p 1 ^ 2 → u₀ p = 0 ∧ ω₀ p = 0) ∧
      (∀ p : ℝ^2, 0 ≤ p 0 → p 0 ≤ 1 → F.swirl p 0 = u₀ p ∧ F.vorticity p 0 = ω₀ p) ∧
      (∀ t ∈ lifeSpan Tp, ∀ x ∈ closedRescaledCell 1,
        F.vorticity (physicalPoint 1 x) t = (1 - x 1) * P.vorticity x t) ∧
      (∀ t ∈ lifeSpan Tp, ∀ x ∈ closedRescaledCell 1,
        P.temperature x t = F.angularMomentum t (physicalPoint 1 x) ^ 2) ∧
      (∀ t ∈ lifeSpan Tp, ∀ x ∈ closedRescaledCell 1,
        P.streamFunction x t = F.stream (physicalPoint 1 x) t) ∧
      ∀ x ∈ closedRescaledCell 1,
        (1 - x 1) * u₀ (physicalPoint 1 x) = ap x ∧ ω₀ (physicalPoint 1 x) = (1 - x 1) * ωp x := by
  -- the angular momentum `a` with `θ = a²`, carried by the particle field from `a_p`
  obtain ⟨a, ha0, ha_sq, ha, ha_slice, ha_deriv⟩ := exists_carriedSwirl hsol hslices hv hTp
    (hap.of_le (by norm_cast)) fun x hx ↦ (hinit x hx).2
  -- at every time a stream function of the cylinder that agrees with the wall stream
  have hex : ∀ t ∈ lifeSpan Tp, ∃ φ : ℝ^2 → ℝ, ContDiff ℝ 3 φ ∧
      (∀ p, φ (coordinateReflection 0 p) = -φ p) ∧ (∀ p, φ (axialReflection p) = -φ p) ∧
      IsStreamFunction 2 (meridianVorticity (periodizeZ two_pos (cellProfile 1
        (weightedReflectionFun 1 (3 * 3) (fun x ↦ P.vorticity x t))))) φ ∧
      EqOn (fun x ↦ P.streamFunction x t) (fun x ↦ φ (physicalPoint 1 x))
        (closedRescaledCell 1) := fun t ht ↦
    exists_physicalStream_of_hasWallSlicesOn (n := 3) (by norm_num) (by omega) hsol hslices ht
  classical
  set φ : ℝ → ℝ^2 → ℝ := fun t ↦ if ht : t ∈ lifeSpan Tp then (hex t ht).choose else 0 with hφdef
  have hφ : ∀ t ∈ lifeSpan Tp, ContDiff ℝ 3 (φ t) ∧
      (∀ p, φ t (coordinateReflection 0 p) = -φ t p) ∧
      IsStreamFunction 2 (meridianVorticity (periodizeZ two_pos (cellProfile 1
        (weightedReflectionFun 1 (3 * 3) (fun x ↦ P.vorticity x t))))) (φ t) ∧
      EqOn (fun x ↦ P.streamFunction x t) (fun x ↦ φ t (physicalPoint 1 x))
        (closedRescaledCell 1) := fun t ht ↦ by
    have h := (hex t ht).choose_spec
    simp only [hφdef, ht, ↓reduceDIte]
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hap8 : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 8 ≤ ‖x‖ → ap x = 0 := fun x _ hx ↦
    (hsupp x (by linarith)).2
  have hωp8 : ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 8 ≤ ‖x‖ → ωp x = 0 := fun x _ hx ↦
    (hsupp x (by linarith)).1
  -- the closed cell `|x| ≤ 1`, `0 ≤ y ≤ 1`, whose line `y = 1` is the axis `r = 0`
  have hcell : ∀ x ∈ closedRescaledCell 1, |x 0| ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := fun x hx ↦ by
    simpa only [closedRescaledCell, Set.mem_ofPred_eq, div_one] using hx
  have haxis : ∀ x : ℝ^2, x 1 = 1 → 1 / 16 ≤ ‖x‖ := fun x h1 ↦ by
    have h := PiLp.norm_apply_le (p := 2) x 1
    rw [Real.norm_eq_abs, h1, abs_one] at h
    linarith
  have hq0 : ∀ x : ℝ^2, (physicalPoint 1 x) 0 = 1 - x 1 := fun x ↦ by simp [physicalPoint]
  have hq1 : ∀ x : ℝ^2, (physicalPoint 1 x) 1 = x 0 := fun x ↦ by simp [physicalPoint]
  have hpt : ∀ x : ℝ^2,
      WithLp.toLp 2 ![(physicalPoint 1 x) 1, 1 - (physicalPoint 1 x) 0] = x := fun x ↦ by
    ext i
    fin_cases i <;> simp [physicalPoint]
  -- the fields are the lifts, the data are the lifts of `a_p` and `ω_p` cut off near `r = 0`;
  -- what is left: the data are the fields at time `0`, and the fields on the closed cell
  refine ⟨liftFields P a φ, wallSwirlData ap, wallVorticityData ωp,
    isClassicalAxisymmetricSolutionOn_liftFields hsol (by omega) hslices hv ha_sq ha ha_slice
      ha_deriv hφ,
    liftFields_hasCylinderSupportsOn hslices ha_sq, liftFields_isAxiallyOddOn hsol hslices,
    contDiff_wallSwirlData hap, contDiff_wallVorticityData hωp, wallSwirlData_even hapeven,
    wallVorticityData_odd hωpodd, fun p ↦ ⟨wallSwirlData_add ap p, wallVorticityData_add ωp p⟩,
    fun p hz hfar ↦ ⟨wallSwirlData_eq_zero (fun x hx ↦ (hsupp x hx).2) hz hfar,
      wallVorticityData_eq_zero (fun x hx ↦ (hsupp x hx).1) hz hfar⟩,
    fun p hp0 hp1 ↦ ⟨?_, ?_⟩, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_,
    fun t ht x hx ↦ (hφ t ht).2.2.2 hx, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have h0 : (fun x ↦ a x 0) = ap := funext ha0
    change cellLift (fun x ↦ a x 0) p / p 0 = _
    rw [h0, wallSwirlData_eq hap8 hp0]
  · change p 0 * cellLift (fun x ↦ P.vorticity x 0) p = _
    rw [wallVorticityData_eq hωp8 hp0, cellLift_eq_mul p, cellLift_eq_mul p,
      (hinit _ (by simp [Real.sqrt_sq hp0]; linarith)).1]
  · -- the angular vorticity is `r` times the vorticity near the wall
    obtain ⟨hx0, hx1, hx2⟩ := hcell x hx
    have hω8 : ∀ y : ℝ^2, 0 ≤ y 1 → 1 / 8 ≤ ‖y‖ → P.vorticity y t = 0 := fun y hy hyr ↦
      (hslices.eq_zero ht hy (by linarith)).1
    change (physicalPoint 1 x) 0 * cellLift (fun y ↦ P.vorticity y t) (physicalPoint 1 x) = _
    rw [cellLift_eq hω8 (by rw [hq0]; linarith) (by rw [hq0]; linarith) (by rw [hq1]; exact hx0),
      hpt, hq0]
  · -- the temperature is the square of the angular momentum `cellLift a`
    obtain ⟨hx0, hx1, hx2⟩ := hcell x hx
    rcases eq_or_lt_of_le hx2 with h1 | h1
    · -- on the axis both sides vanish
      rw [(hslices.eq_zero ht hx1 (haxis x h1)).2]
      simp [AxisymmetricFields.angularMomentum, hq0, h1]
    have ha8 : ∀ y : ℝ^2, 0 ≤ y 1 → 1 / 8 ≤ ‖y‖ → a y t = 0 := fun y hy hyr ↦
      eq_zero_of_temperature (ha_sq t ht y hy) (hslices.eq_zero ht hy (by linarith)).2
    rw [liftFields_angularMomentum_eq t (by rw [hq0]; exact (sub_pos.2 h1).ne'),
      cellLift_eq ha8 (by rw [hq0]; linarith) (by rw [hq0]; linarith) (by rw [hq1]; exact hx0),
      hpt, ha_sq t ht x hx1]
  · -- the angular momentum of the data is `a_p`
    obtain ⟨hx0, hx1, hx2⟩ := hcell x hx
    rcases eq_or_lt_of_le hx2 with h1 | h1
    · -- on the axis both sides vanish
      rw [h1, sub_self, zero_mul, (hsupp x (haxis x h1)).2]
    have hne : 1 - x 1 ≠ 0 := (sub_pos.2 h1).ne'
    rw [wallSwirlData_eq hap8 (by rw [hq0]; linarith),
      cellLift_eq hap8 (by rw [hq0]; linarith) (by rw [hq0]; linarith) (by rw [hq1]; exact hx0),
      hpt, hq0]
    field_simp
  · -- the angular vorticity of the data is `r ω_p`
    obtain ⟨hx0, hx1, hx2⟩ := hcell x hx
    rw [wallVorticityData_eq hωp8 (by rw [hq0]; linarith),
      cellLift_eq hωp8 (by rw [hq0]; linarith) (by rw [hq0]; linarith) (by rw [hq1]; exact hx0),
      hpt, hq0]

end Euler.BoundaryBlowup
