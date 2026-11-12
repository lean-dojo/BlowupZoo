/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Curve

/-!
# The strong H³ solution class on a finite Euclidean slab

The velocity is a continuous curve in the `H³` completion, its time derivative is taken in
`L²`, and the equation holds almost everywhere in space. The pressure is any `C¹` spatial
potential; its gradient is square integrable as a consequence of the equation
(`StrongSolutionOnIcc.pressureGradient_memLp`).

## Main definitions

* `weakAdvection`, `weakLaplacian`, `weakDivergence`: the operators built from weak jets.
* `StrongSolutionOnIcc`: a strong `H³` solution on a closed slab.
* `StrongH3Solution`: a strong `H³` solution on a half-open lifespan.

## Main results

* `StrongSolutionOnIcc.pressureGradient_memLp`: the pressure gradient is square integrable.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokesR3.H3Comparison

open ProblemStatement

/-- The advection `∑ᵢ uᵢ ∂ᵢu` built from weak first derivatives. -/
def weakAdvection (u : ℝ^3 → ℝ^3) (du : Fin 3 → ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 :=
  ∑ i, u x i • du i x

/-- The Laplacian `∑ᵢ ∂ᵢ∂ᵢu` built from weak second derivatives. -/
def weakLaplacian (ddu : Fin 3 → Fin 3 → ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 :=
  ∑ i, ddu i i x

/-- The divergence `∑ᵢ ∂ᵢuᵢ` built from weak first derivatives. -/
def weakDivergence (du : Fin 3 → ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ := ∑ i, du i x i

/-- Strong solutions on a closed time slab: `H³` in space, with an `L²` time derivative at
interior times. -/
structure StrongSolutionOnIcc (ν : ℝ) (f : VelocityField) (a b : ℝ)
    (u : VelocityField) (p : PressureField) where
  /-- The closed time slab has strictly ordered endpoints. -/
  time_lt : a < b
  /-- The velocity as an `H³` curve on the slab. -/
  curve : H3Curve u (Icc a b)
  /-- The `L²` time derivative of the velocity. -/
  timeDerivative : VelocityField
  /-- The chosen velocity time derivative belongs to spatial `L²` at interior times. -/
  timeDerivative_memLp : ∀ t ∈ Ioo a b, MemLp (fun x ↦ timeDerivative (t, x)) 2 volume
  /-- The velocity curve has the chosen `L²` time derivative at interior times. -/
  hasDerivAt_velocity : ∀ t (ht : t ∈ Ioo a b),
    HasDerivAt curve.velocityLp
      ((timeDerivative_memLp t ht).toLp (fun x ↦ timeDerivative (t, x))) t
  /-- The pressure is continuously differentiable in space at interior times. -/
  pressure_C1 : ∀ t ∈ Ioo a b, ContDiff ℝ 1 (fun x ↦ p (t, x))
  /-- The weak spatial divergence vanishes almost everywhere at interior times. -/
  divergence_free : ∀ t ∈ Ioo a b,
    ∀ᵐ x ∂volume, weakDivergence (fun i x ↦ curve.first i (t, x)) x = 0
  /-- The Navier–Stokes equation holds spatially almost everywhere at interior times. -/
  navier_stokes : ∀ t ∈ Ioo a b, ∀ᵐ x ∂volume,
    timeDerivative (t, x) + weakAdvection (fun x ↦ u (t, x))
        (fun i x ↦ curve.first i (t, x)) x -
      ν • weakLaplacian (fun i j x ↦ curve.second i j (t, x)) x +
      NavierStokes.ProblemStatement.pressureGradient p t x = f (t, x)

/-- A bounded continuous field with `L²` weak derivatives has `L²` advection. -/
private theorem weakAdvection_memLp {u : ℝ^3 → ℝ^3} {du : Fin 3 → ℝ^3 → ℝ^3}
    (hu : Continuous u) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖u x‖ ≤ B)
    (hd : ∀ i, MemLp (du i) 2 volume) : MemLp (weakAdvection u du) 2 volume := by
  apply memLp_finsetSum
  intro i _
  apply ((hd i).const_smul B).mono
  · exact ((EuclideanSpace.proj i).continuous.comp hu).aestronglyMeasurable.smul
      (hd i).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (u x) i).trans (hb x))
      (norm_nonneg _)

/-- The pressure gradient of a strong `H³` solution is square integrable, since the equation
writes it as a sum of `L²` fields. -/
theorem StrongSolutionOnIcc.pressureGradient_memLp {ν a b : ℝ} {f u : VelocityField}
    {p : PressureField} (h : StrongSolutionOnIcc ν f a b u p)
    {t : ℝ} (ht : t ∈ Ioo a b) (hf : MemLp (fun x ↦ f (t, x)) 2 volume) :
    MemLp (fun x ↦ NavierStokes.ProblemStatement.pressureGradient p t x) 2 volume := by
  have htt : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hd := h.curve.approximation t htt
  have had := weakAdvection_memLp (h.curve.spatial_continuous t htt)
    (mul_nonneg (by norm_num) (h.curve.normAt_nonneg t)) (h.curve.norm_le htt)
    hd.derivative_memLp
  have hla : MemLp (weakLaplacian (fun i j x ↦ h.curve.second i j (t, x))) 2 volume := by
    apply memLp_finsetSum
    intro i _
    exact hd.second_memLp i i
  apply (hf.sub ((h.timeDerivative_memLp t ht).add had) |>.add (hla.const_smul ν)).ae_eq
  filter_upwards [h.navier_stokes t ht] with x hx
  change f (t, x) - (h.timeDerivative (t, x) + weakAdvection (fun x ↦ u (t, x))
    (fun i x ↦ h.curve.first i (t, x)) x) +
      ν • weakLaplacian (fun i j x ↦ h.curve.second i j (t, x)) x = _
  rw [← hx]
  abel

/-- A strong H³ solution on a half-open lifespan. The same velocity and
pressure solve the equation on every shorter closed slab. -/
structure StrongH3Solution (ν : ℝ) (f : VelocityField) (initial : ℝ^3 → ℝ^3)
    (T : ℝ) (u : VelocityField) (p : PressureField) where
  /-- The lifespan parameter is positive. -/
  lifespan_pos : 0 < T
  /-- The velocity agrees pointwise with the initial datum at time zero. -/
  initial_velocity : ∀ x, u (0, x) = initial x
  /-- The solution on each closed slab `[0, S]` with `0 < S < T`. -/
  onShorterInterval : ∀ S ∈ Ioo (0 : ℝ) T, StrongSolutionOnIcc ν f 0 S u p

end NavierStokesR3.H3Comparison
