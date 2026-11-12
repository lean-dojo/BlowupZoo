/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import PDE.Analysis.Evolution.Time.GronwallInterior
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# A scalar bound for the forced energy inequality

The integrating factor controls an energy whose time derivative is bounded by
the energy plus a constant. Only derivatives in the interior of the time
interval are required.
-/


public section

noncomputable section

open Set

namespace NavierStokesR3.ScalarEnergyBound

/-- The scalar forced Gronwall estimate with zero initial energy. -/
theorem forced_gronwall {T C : ℝ} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 = 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ E t + C) :
    ∀ t ∈ Icc 0 T, E t ≤ C * (Real.exp t - 1) := by
  rcases hT.eq_or_lt with rfl | _
  · simp [hinitial]
  have h := PDE.Analysis.Evolution.le_gronwallBound_of_deriv_le_interior
    hcont (fun t ht ↦ (hderiv t ht).differentiableAt) hinitial.le
    (K := 1) (ε := C) (fun t ht ↦ by
      simpa only [(hderiv t ht).deriv, one_mul] using hbound t ht)
  simpa only [gronwallBound_of_K_ne_0 one_ne_zero, zero_mul, zero_add,
    div_one, one_mul, sub_zero] using h

/-- A bound independent of the endpoint of an interval contained in `[0, 1]`. -/
theorem forced_gronwall_uniform {T C : ℝ} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hC : 0 ≤ C)
    (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 = 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ E t + C) :
    ∀ t ∈ Icc 0 T, E t ≤ C * Real.exp 1 := by
  intro t ht
  calc
    E t ≤ C * (Real.exp t - 1) :=
      forced_gronwall hT hcont hinitial hderiv hbound t ht
    _ ≤ C * Real.exp t := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ht.2.trans hT1)) hC

end NavierStokesR3.ScalarEnergyBound
