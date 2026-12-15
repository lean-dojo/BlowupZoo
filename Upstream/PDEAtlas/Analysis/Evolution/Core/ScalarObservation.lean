module

public import PDE.Analysis.Evolution.ODE.Linear.Scalar.Constant

/-!
# A scalar observation of an evolution

## Motivation
When does one scalar measurement of a vector trajectory evolve exponentially?

## The idea
Apply the linear observation to the derivative and solve the resulting homogeneous scalar equation.

## Main results
* `observe_eq_exp_mul_of_hasDerivAt` (all): obtain the right endpoint from the left.

## Relations
Uses `eq_scalarLinearSolution_const_of_hasDerivAt`; applied to `FrozenProfile.jetFlow_observe_eq`.

## What stays open
The observed derivative identity is an input; no spectral completeness is required or concluded.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.Evolution

/-- If the observed derivative equals a constant times the observed value on the open interval,
the two endpoint values are related by the scalar exponential. -/
theorem observe_eq_exp_mul_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {u v : ℝ → E} {rate start stop : ℝ} (ht : start ≤ stop)
    (hc : ContinuousOn u (Set.Icc start stop)) (hu : ∀ s ∈ Set.Ioo start stop, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Set.Ioo start stop, L (v s) = rate * L (u s)) :
    L (u stop) = Real.exp (rate * (stop - start)) * L (u start) := by
  let f := fun s ↦ L (u s)
  have hd (s : ℝ) (hs : s ∈ Set.Ioo start stop) : HasDerivAt f (rate * f s) s := by
    simpa only [Function.comp_def, hv s hs, f] using L.hasFDerivAt.comp_hasDerivAt s (hu s hs)
  have h := eq_scalarLinearSolution_const_of_hasDerivAt (κ := -rate) (r := f) (f := fun _ ↦ 0) ht
    (L.continuous.comp_continuousOn hc) continuousOn_const (fun s hs ↦ by simpa using hd s hs)
  simpa [scalarLinearSolution_const_eq_exp_mul_add_integral, f] using h

end PDE.Analysis.Evolution
