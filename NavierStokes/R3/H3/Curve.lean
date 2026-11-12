/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Approximation.Uniform
import NavierStokes.R3.H3.Definitions
import NavierStokes.R3.H3.Approximation.CompactHelpers

/-!
# Curves in the whole-space H³ topology

The topology is the finite product of the ordinary L² topologies of the
velocity and every weak coordinate derivative through order three. The weak
jets come from one smooth compact approximation at each time.

## Main definitions

* `H3Curve`: a curve that is continuous in `L²` together with its weak jets through order
  three.
* `normAt`: the weak `H³` norm at time `t`.

## Main results

* `norm_le`: the supremum bound `‖u(t, x)‖ ≤ 3 ‖u(t)‖_{H³}`.
* `uniform_speed_bound`: an `H³` curve on a closed interval has bounded speed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokesR3.H3Comparison

open ProblemStatement H3Embedding

/-- A continuous `H³` curve: continuous slices with weak derivative jets through order three,
each continuous in time as a curve in `L²`. -/
structure H3Curve (u : VelocityField) (s : Set ℝ) where
  /-- The weak first derivatives `∂ᵢu`. -/
  first : Fin 3 → VelocityField
  /-- The weak second derivatives `∂ᵢ∂ⱼu`. -/
  second : Fin 3 → Fin 3 → VelocityField
  /-- The weak third derivatives `∂ᵢ∂ⱼ∂ₖu`. -/
  third : Fin 3 → Fin 3 → Fin 3 → VelocityField
  /-- Each velocity slice at a time in s is continuous in space. -/
  spatial_continuous : ∀ t ∈ s, Continuous (fun x ↦ u (t, x))
  /-- At each time, a smooth compact approximation of the slice realizing the weak jets. -/
  approximation : ∀ t ∈ s, H3Approximation (fun x ↦ u (t, x))
    (fun i x ↦ first i (t, x)) (fun i j x ↦ second i j (t, x))
    (fun i j k x ↦ third i j k (t, x))
  /-- The velocity slices form a continuous L² curve on s. -/
  velocity_continuous : Continuous (fun t : s ↦
    ((approximation t t.property).memLp).toLp (fun x ↦ u (t, x)))
  /-- Each first weak spatial derivative forms a continuous L² curve on s. -/
  first_continuous : ∀ i, Continuous (fun t : s ↦
    ((approximation t t.property).derivative_memLp i).toLp (fun x ↦ first i (t, x)))
  /-- Each second weak spatial derivative forms a continuous L² curve on s. -/
  second_continuous : ∀ i j, Continuous (fun t : s ↦
    ((approximation t t.property).second_memLp i j).toLp (fun x ↦ second i j (t, x)))
  /-- Each third weak spatial derivative forms a continuous L² curve on s. -/
  third_continuous : ∀ i j k, Continuous (fun t : s ↦
    ((approximation t t.property).third_memLp i j k).toLp (fun x ↦ third i j k (t, x)))

namespace H3Curve

variable {u : VelocityField} {s : Set ℝ}

/-- The weak `H³` norm of the curve at time `t`. -/
def normAt (h : H3Curve u s) (t : ℝ) : ℝ :=
  weakH3Norm (fun x ↦ u (t, x)) (fun i x ↦ h.first i (t, x))
    (fun i j x ↦ h.second i j (t, x)) (fun i j k x ↦ h.third i j k (t, x))

/-- The `H³` norm of the curve is nonnegative. -/
theorem normAt_nonneg (h : H3Curve u s) (t : ℝ) : 0 ≤ h.normAt t := Real.sqrt_nonneg _

/-- The supremum bound `‖u(t, x)‖ ≤ 3 ‖u(t)‖_{H³}` along the curve. -/
theorem norm_le (h : H3Curve u s) {t : ℝ} (ht : t ∈ s) (x : ℝ^3) :
    ‖u (t, x)‖ ≤ 3 * h.normAt t :=
  norm_le_weakH3Norm (h.approximation t ht) (h.spatial_continuous t ht) x

/-- An `L²`-continuous family has continuous squared energy. -/
private theorem continuous_squareEnergy {ι : Type*} [TopologicalSpace ι]
    {f : ι → ℝ^3 → ℝ^3} (hf : ∀ t, MemLp (f t) 2 volume)
    (hc : Continuous (fun t ↦ (hf t).toLp (f t))) :
    Continuous (fun t ↦ squareEnergy (f t)) := by
  rw [funext fun t ↦ squareEnergy_eq_norm_toLp (hf t)]
  exact hc.norm.pow 2

/-- The `H³` norm is continuous along the curve, on the time set. -/
private theorem continuous_normAt_restrict (h : H3Curve u s) :
    Continuous (fun t : s ↦ h.normAt t) := by
  have h0 := continuous_squareEnergy (fun t : s ↦ (h.approximation t t.property).memLp)
    h.velocity_continuous
  have h1 (i) := continuous_squareEnergy
    (fun t : s ↦ (h.approximation t t.property).derivative_memLp i) (h.first_continuous i)
  have h2 (i j) := continuous_squareEnergy
    (fun t : s ↦ (h.approximation t t.property).second_memLp i j) (h.second_continuous i j)
  have h3 (i j k) := continuous_squareEnergy
    (fun t : s ↦ (h.approximation t t.property).third_memLp i j k) (h.third_continuous i j k)
  have hs2 := continuous_finsetSum Finset.univ (fun i _ ↦
    continuous_finsetSum Finset.univ (fun j _ ↦ h2 i j))
  have hs3 := continuous_finsetSum Finset.univ (fun i _ ↦
    continuous_finsetSum Finset.univ (fun j _ ↦
      continuous_finsetSum Finset.univ (fun k _ ↦ h3 i j k)))
  have hm := ((((((h0.add (h1 0)).add (h1 1)).add (h1 2)).add (h2 1 0)).add
    (h2 2 0)).add (h2 2 1))
  exact (((hm.add (h3 2 1 0)).add hs2).add hs3).sqrt

/-- The `H³` norm is continuous on the time set. -/
private theorem continuousOn_normAt (h : H3Curve u s) : ContinuousOn h.normAt s :=
  continuousOn_iff_continuous_domRestrict.mpr h.continuous_normAt_restrict

/-- The `L²` velocity curve, extended by zero off its time set. -/
def velocityLp (h : H3Curve u s) (t : ℝ) : Lp ℝ^3 2 (volume : Measure ℝ^3) := by
  classical
  exact if ht : t ∈ s then (h.approximation t ht).memLp.toLp (fun x ↦ u (t, x)) else 0

/-- On the time set the `L²` velocity is the class of the slice. -/
theorem velocityLp_eq (h : H3Curve u s) {t : ℝ} (ht : t ∈ s) :
    h.velocityLp t = (h.approximation t ht).memLp.toLp (fun x ↦ u (t, x)) := by
  simp only [velocityLp, dite_eq_left ht]

/-- The `L²` velocity is continuous on the time set. -/
theorem continuousOn_velocityLp (h : H3Curve u s) : ContinuousOn h.velocityLp s :=
  continuousOn_iff_continuous_domRestrict.mpr
    (h.velocity_continuous.congr fun t ↦ (h.velocityLp_eq t.property).symm)

/-- Restriction of an `H³` curve to a smaller time set. -/
def restrict (h : H3Curve u s) {r : Set ℝ} (hrs : r ⊆ s) : H3Curve u r where
  first := h.first
  second := h.second
  third := h.third
  spatial_continuous := fun t ht ↦ h.spatial_continuous t (hrs ht)
  approximation := fun t ht ↦ h.approximation t (hrs ht)
  velocity_continuous := h.velocity_continuous.comp
    (continuous_subtype_val.subtype_mk (fun t : r ↦ hrs t.property))
  first_continuous := fun i ↦ (h.first_continuous i).comp
    (continuous_subtype_val.subtype_mk (fun t : r ↦ hrs t.property))
  second_continuous := fun i j ↦ (h.second_continuous i j).comp
    (continuous_subtype_val.subtype_mk (fun t : r ↦ hrs t.property))
  third_continuous := fun i j k ↦ (h.third_continuous i j k).comp
    (continuous_subtype_val.subtype_mk (fun t : r ↦ hrs t.property))

/-- On a closed interval an `H³` curve has bounded speed. -/
theorem uniform_speed_bound {a b : ℝ} (h : H3Curve u (Icc a b)) :
    ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x : ℝ^3, ‖u (t, x)‖ ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn_normAt
  exact ⟨3 * C, fun t ht x ↦ (h.norm_le ht x).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC t ht)) (by norm_num))⟩

end H3Curve

end NavierStokesR3.H3Comparison
